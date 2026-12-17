//! Zero-knowledge STARK configuration.
//!
//! Same field, permutation, and challenger as `config`, but every Merkle leaf
//! is salted (`MerkleTreeHidingMmcs`) and the FRI batch carries random
//! codewords plus a blinding polynomial per instance (`HidingFriPcs`), so
//! query openings and out-of-domain values reveal nothing about the witness.
//!
//! **LogUp terminals.** Each table's published terminal
//! is masked: `terminal_i = bus_sum_i + gamma * d_i`, with secret offsets
//! `d_i` in the extension field summing to zero over the five tables, written
//! into the last [`TERMINAL_MASK_WIDTH`] columns of each main trace
//! (`matrix.rs`), and `gamma` the third lookup challenge (vendored fork,
//! `terminal_mask.rs`). [`terminal_offsets`] draws the offsets from OS
//! entropy; [`terminal_offsets_with`] from a caller's stream.
//!
//! **FRI point.** The same as `config.rs`: `log_blowup`
//! 1, 256 queries, 22 bits of query grinding, constant final polynomial.
//! `HidingFriPcs` commits each trace of height `n` interleaved with `n` random
//! rows over a domain of size `2n`, so every committed polynomial (randomized
//! main and permutation traces, zero-interleaved preprocessed traces, the
//! randomization polynomial, each blinded quotient chunk) has degree `< 2n`
//! and is committed on a `4n` LDE: rate 1/2, as in the non-ZK config. Under
//! unique decoding each query gives `-log2(3/4) ≈ 0.415` proven bits, so
//! 256 queries + 22 PoW bits ≈ 128.2 bits (spec-v4.1 §1).
//!
//! That needs every AIR at constraint degree ≤ 2 (`tests/audit4_degree.rs`
//! asserts it): the quotient of degree-2 constraints over a degree-`< 2n`
//! trace has degree `< 3n`, which fits `2^(log_chunks + is_zk) = 4` chunks of
//! degree `< n`, and each blinded chunk (degree `< 2n`) fits the `4n` LDE.
//! The quotient domain (`4n`) is then the LDE itself. A
//! degree-3 AIR would need 8 chunks on an `8n` quotient domain, i.e.
//! `log_blowup 2` — this is why zk-optimized-lrup keeps degree-2 constraint
//! forms.
//!
//! **Hiding budget.** Every table is padded to at least [`ZK_MIN_HEIGHT`]
//! rows (`lib.rs`, `prove_parts_zk` / `verify_parts_zk`).
//!
//! **RNG.** `ChaCha20Rng` streams:
//! - witness salts / blinding (`make_zk_config`) and the terminal-mask
//!   offsets ([`terminal_offsets`]) come from OS entropy;
//! - the formula commitment `com_F` (the prover-committed preprocessed
//!   round: T_input's skeleton, the only preprocessed matrix in ZK mode)
//!   is committed under [`formula_commit_config`], whose
//!   salt and blinding streams are keyed by the secret **formula seed** (the
//!   `.fopen` opening), so a holder of the seed and the CNF can recompute
//!   `com_F`;
//! - verification, the lookup layout and the shared-challenge transcript
//!   commit nothing: they use [`make_zk_verifier_config`], whose streams are
//!   all zeros. There is no transparent preprocessed commitment in ZK mode.
//!
//! - sharded ZK (`zk_sharded.rs`) derives every shard's salt and blinding
//!   streams and all terminal-mask offsets from one secret per-run seed
//!   ([`fresh_run_seed`], [`shard_zk_config`], [`run_terminal_offsets`]), so
//!   that the phase-2 recommit replays phase 1 bit for bit.
//!
//! ChaCha20 rather than `SmallRng` (xoshiro, not a CSPRNG): the salts and
//! blinding are the secret that makes the proof hiding, and sharded ZK
//! replays them from per-shard streams of one run seed, which needs a
//! cryptographic PRG (and a PRF keyed by the seed: see [`derived_stream`]). The portable ChaCha20 stream (not `StdRng`, whose
//! algorithm rand may change) also keeps the deterministic preprocessed
//! commitment stable across rand releases.
//!
//! p3 0.6.3's hiding MMCS and PCS require `R: Clone` and clone the stream
//! verbatim; `chacha20` 0.10 withholds `Clone` on purpose. [`ZkRng`] wraps it
//! and *forks* on clone, drawing the clone's seed from the original — the
//! semantics p3 0.9 gives its hiding MMCS/PCS (`hiding_mmcs.rs`: "Cloning
//! forks the RNG stream"). The clone in [`make_zk_config_with`] (the FRI
//! commit-phase MMCS is a clone of the trace MMCS) therefore salts with a
//! fresh stream instead of repeating the trace commitments' salts, as a
//! verbatim-cloned `SmallRng` would. Forking is deterministic in the seed, so
//! a seeded config still reproduces its commitments.

use std::convert::Infallible;
use std::sync::Mutex;

use chacha20::ChaCha20Rng;
use p3_commit::ExtensionMmcs;
use p3_batch_stark::zero_sum_offsets;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_uni_stark::StarkConfig;
use rand::rngs::SysRng;
use rand::{Rng, SeedableRng, TryCryptoRng, TryRng};

use crate::config::{
    CAP_HEIGHT, DIGEST_ELEMS, poseidon_perm, Challenge, Challenger, Dft, MyCompress, MyHash, Val,
};

/// Salt elements per committed row (4 Goldilocks elements, ~256 bits).
const SALT_ELEMS: usize = 4;
/// Random codewords appended to every committed matrix. At least the
/// extension degree (3); upstream p3 0.9 checks that bound, 0.6.3 does not.
/// Not derived beyond that (open).
pub(crate) const NUM_RANDOM_CODEWORDS: usize = 4;

/// FRI queries of the ZK config (same as `config.rs`).
const ZK_NUM_QUERIES: usize = 256;

/// The secret-stream PRG of both the hiding MMCS and `HidingFriPcs`:
/// ChaCha20, forking on clone (module docs). The mutex only serves `clone`,
/// which must advance the original through `&self`; draws take `&mut self`
/// and bypass it. `None` is the all-zero stream of
/// [`make_zk_verifier_config`] (a config that never commits).
pub struct ZkRng(Option<Mutex<ChaCha20Rng>>);

impl ZkRng {
    fn new(rng: ChaCha20Rng) -> Self {
        Self(Some(Mutex::new(rng)))
    }

    /// The all-zero stream (clones are zero streams too).
    fn zero() -> Self {
        Self(None)
    }

    fn inner(&mut self) -> Option<&mut ChaCha20Rng> {
        self.0.as_mut().map(|m| m.get_mut().unwrap_or_else(|e| e.into_inner()))
    }
}

impl Clone for ZkRng {
    /// A fresh ChaCha20 stream seeded from this one (p3 0.9's fork).
    fn clone(&self) -> Self {
        match &self.0 {
            None => Self::zero(),
            Some(m) => {
                let mut parent = m.lock().unwrap_or_else(|e| e.into_inner());
                Self::new(ChaCha20Rng::from_rng(&mut *parent))
            }
        }
    }
}

impl TryRng for ZkRng {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.inner().map_or(0, |r| r.next_u32()))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(self.inner().map_or(0, |r| r.next_u64()))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        match self.inner() {
            Some(r) => r.fill_bytes(dst),
            None => dst.fill(0),
        }
        Ok(())
    }
}

impl TryCryptoRng for ZkRng {}

impl SeedableRng for ZkRng {
    type Seed = <ChaCha20Rng as SeedableRng>::Seed;

    fn from_seed(seed: Self::Seed) -> Self {
        Self::new(ChaCha20Rng::from_seed(seed))
    }
}

/// The shortest table the ZK config commits: `2 * (num_queries + D * 2)`
/// rounded up to a power of two, `2 * (256 + 3 * 2) = 524` → 1024.
///
/// The hiding argument of `HidingFriPcs` (eprint 2024/1037 §4.2) needs each
/// committed column to carry more random rows than the verifier sees values:
/// every query opens one LDE row and each of the (at most 2: `zeta`, `zeta·g`)
/// opening points gives `D` base-field values. Upstream p3 0.9 refuses to
/// commit below this budget; p3 0.6.3 has no check, so this tree enforces it
/// by padding.
pub const ZK_MIN_HEIGHT: usize =
    (2 * (ZK_NUM_QUERIES + <Challenge as BasedVectorSpace<Val>>::DIMENSION * 2))
        .next_power_of_two();

const _: () = assert!(ZK_MIN_HEIGHT == 1024);

type HidingMmcs = MerkleTreeHidingMmcs<
    <Val as Field>::Packing,
    <Val as Field>::Packing,
    MyHash,
    MyCompress,
    ZkRng,
    2,
    DIGEST_ELEMS,
    SALT_ELEMS,
>;
#[cfg(not(feature = "test-hooks"))]
type ZkValMmcs = HidingMmcs;
#[cfg(feature = "test-hooks")]
type ZkValMmcs = crate::test_hooks::CapPadMmcs<HidingMmcs>;
type ZkChallengeMmcs = ExtensionMmcs<Val, Challenge, ZkValMmcs>;
type ZkPcs = HidingFriPcs<Val, Dft, ZkValMmcs, ZkChallengeMmcs, ZkRng>;

pub type ZkConfig = StarkConfig<ZkPcs, Challenge, Challenger>;
pub type ZkPcsError = <ZkPcs as p3_commit::Pcs<Challenge, Challenger>>::Error;

/// The ZK config over caller-supplied salt and blinding streams. Sharded ZK
/// calls this with per-shard streams derived from one secret run seed
/// ([`shard_zk_config`]), so that the phase-2 recommit replays phase 1.
pub(crate) fn make_zk_config_with(salt_rng: ZkRng, blind_rng: ZkRng) -> ZkConfig {
    let perm = poseidon_perm();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let val_mmcs =
        crate::test_hooks::wrap(HidingMmcs::new(hash, compress, CAP_HEIGHT, salt_rng));
    let challenge_mmcs = ZkChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft::default();
    // The non-ZK proven-128 point (module docs): every committed polynomial
    // has degree < 2n on a 4n LDE, so log_blowup 1 is rate 1/2 here too.
    let fri_params = FriParameters {
        log_blowup: 1,
        log_final_poly_len: 0,
        max_log_arity: 3,
        num_queries: ZK_NUM_QUERIES,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 22,
        mmcs: challenge_mmcs,
    };
    let pcs = ZkPcs::new(dft, val_mmcs, fri_params, NUM_RANDOM_CODEWORDS, blind_rng);
    let challenger = Challenger::new(perm);
    StarkConfig::new(pcs, challenger)
}

/// Proving config: leaf salts and blinding polynomials come from OS entropy.
/// A predictable seed here would void the hiding entirely.
pub fn make_zk_config() -> ZkConfig {
    let salt_rng = ZkRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    let blind_rng = ZkRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    make_zk_config_with(salt_rng, blind_rng)
}

/// A ZK config that draws only zeros: for everything that commits nothing
/// — the verifier (`verify_batch*`, `shard_binding`, the shared-challenge
/// transcript), the lookup layout and degree inference of `ProverData`
/// construction, the planner's widths. Its salts and blinding would be
/// public constants, so it must never commit a witness (the prover commits
/// under [`make_zk_config`], [`shard_zk_config`] and
/// [`formula_commit_config`]).
pub fn make_zk_verifier_config() -> ZkConfig {
    make_zk_config_with(ZkRng::zero(), ZkRng::zero())
}

/// Main-trace columns that carry a table's terminal-mask offset in ZK mode:
/// the extension degree (3). Every ZK main trace is this much wider than its
/// non-ZK one.
pub const TERMINAL_MASK_WIDTH: usize = <Challenge as BasedVectorSpace<Val>>::DIMENSION;

const _: () = assert!(TERMINAL_MASK_WIDTH == 3);

/// A uniform Goldilocks element: rejection sampling on the low 64 bits (the
/// order is just below 2^64, so a draw is rejected with probability < 2^-32).
fn uniform_val(rng: &mut ZkRng) -> Val {
    loop {
        let x = rng.next_u64();
        if x < Val::ORDER_U64 {
            return Val::from_u64(x);
        }
    }
}

/// A uniform extension-field element (three uniform coefficients).
fn uniform_challenge(rng: &mut ZkRng) -> Challenge {
    Challenge::from_basis_coefficients_fn(|_| uniform_val(rng))
}

/// Terminal-mask offsets for `n` lookup tables from `rng`: the first `n - 1`
/// uniform over the extension field, the last minus their sum, so the
/// published terminals still sum to zero (`n = 1` gives `[0]`).
///
/// Sharded ZK calls this once per run ([`run_terminal_offsets`]), for the
/// lookup tables of *all* shards, and hands each shard its slice: the
/// offsets must cancel over the whole shard set, not per shard
///.
pub(crate) fn terminal_offsets_with(rng: &mut ZkRng, n: usize) -> Vec<Challenge> {
    zero_sum_offsets(n, || uniform_challenge(rng))
}

/// [`terminal_offsets_with`] over a fresh OS-seeded stream. A predictable
/// stream here would unmask the terminals.
pub(crate) fn terminal_offsets(n: usize) -> Vec<Challenge> {
    let mut rng = ZkRng::try_from_rng(&mut SysRng).expect("OS entropy unavailable");
    terminal_offsets_with(&mut rng, n)
}

/// The secret of one sharded ZK prove: 32 bytes from OS
/// entropy, drawn once per run, never serialized. Every shard's salt and
/// blinding streams and every terminal-mask offset are derived from it.
pub(crate) type RunSeed = [u8; 32];

/// A fresh [`RunSeed`] from `SysRng`.
pub(crate) fn fresh_run_seed() -> RunSeed {
    let mut seed = [0u8; 32];
    let mut os = SysRng;
    os.try_fill_bytes(&mut seed).expect("OS entropy unavailable");
    seed
}

/// Domain tag of a shard's MMCS salt stream ("SALT").
const TAG_SALT: u32 = 0x5341_4C54;
/// Domain tag of a shard's `HidingFriPcs` blinding stream ("BLND").
const TAG_BLIND: u32 = 0x424C_4E44;
/// Domain tag of the run's terminal-mask offset stream ("OFFS").
const TAG_OFFSETS: u32 = 0x4F46_4653;
/// Domain tag of the formula-commitment streams ("CMTF"), keyed by the
/// formula seed: index 0 salts, index 1 blinding ([`formula_commit_config`]).
const TAG_CMTF: u32 = 0x434D_5446;
/// Domain tag of the stream a sharded run draws its formula seed from
/// ("FSED", index 0, keyed by the run seed; [`formula_seed_of_run`]).
const TAG_FORMULA_SEED: u32 = 0x4653_4544;

/// The ChaCha20 stream keyed by `seed` with 64-bit stream id (nonce)
/// `tag << 32 | index`, from word 0. Distinct `(tag, index)` pairs are
/// distinct ChaCha20 nonces under one key, i.e. independent pseudorandom
/// streams (ChaCha20 as a PRF of the nonce); each is reproducible from the
/// seed alone.
fn derived_stream(seed: &RunSeed, tag: u32, index: u32) -> ZkRng {
    let mut rng = ChaCha20Rng::from_seed(*seed);
    rng.set_stream((u64::from(tag) << 32) | u64::from(index));
    ZkRng::new(rng)
}

/// Shard `shard`'s proving config: salts from stream `("SALT", shard)`,
/// blinding from stream `("BLND", shard)` ([`derived_stream`]). Building it
/// twice from the same seed gives configs that draw identical sequences
/// (including the fork-on-clone of the salt stream inside
/// [`make_zk_config_with`]), so a fresh config per pass reproduces the
/// phase-1 main commitment exactly.
pub(crate) fn shard_zk_config(seed: &RunSeed, shard: u32) -> ZkConfig {
    make_zk_config_with(
        derived_stream(seed, TAG_SALT, shard),
        derived_stream(seed, TAG_BLIND, shard),
    )
}

/// The secret of the formula commitment `com_F`: the
/// key of [`formula_commit_config`]'s streams, written to the `.fopen`
/// opening file. Revealing it (with the CNF) lets a designated verifier
/// recompute `com_F`; it says nothing about the rest of the proof's
/// randomness (a fresh OS seed in monolithic ZK; in sharded ZK the first
/// 32 bytes of stream `("FSED", 0)` of the run seed, [`formula_seed_of_run`],
/// a PRF output from which the run seed is not recoverable).
pub type FormulaSeed = [u8; 32];

/// A sharded run's formula seed: the first 32 bytes of stream
/// `("FSED", 0)` keyed by the run seed. Both phases derive the same seed,
/// so shard 0's preprocessed commitment replays.
pub(crate) fn formula_seed_of_run(seed: &RunSeed) -> FormulaSeed {
    let mut rng = derived_stream(seed, TAG_FORMULA_SEED, 0);
    let mut out = [0u8; 32];
    rng.fill_bytes(&mut out);
    out
}

/// The config `com_F` is committed under: salts from stream `("CMTF", 0)`,
/// blinding (interleaved random rows, random codewords) from `("CMTF", 1)`,
/// both keyed by the formula seed. The skeleton commitment is its only PCS
/// call, so the root is a function of the skeleton and the seed.
pub fn formula_commit_config(seed: &FormulaSeed) -> ZkConfig {
    make_zk_config_with(
        derived_stream(seed, TAG_CMTF, 0),
        derived_stream(seed, TAG_CMTF, 1),
    )
}

/// The run's terminal-mask offsets, one per lookup table of every shard
/// (`tables_per_shard[s]` tables in shard `s`): [`terminal_offsets_with`] over
/// stream `("OFFS", 0)` for all tables at once, in (shard, table) order, then
/// split per shard. Every offset is uniform except the last table of the last
/// shard, which is minus the sum of all others: the offsets cancel over the
/// whole shard set and (with overwhelming probability) not within any shard.
pub(crate) fn run_terminal_offsets(seed: &RunSeed, tables_per_shard: &[usize]) -> Vec<Vec<Challenge>> {
    let total = tables_per_shard.iter().sum();
    let mut rng = derived_stream(seed, TAG_OFFSETS, 0);
    let mut flat = terminal_offsets_with(&mut rng, total).into_iter();
    tables_per_shard
        .iter()
        .map(|&n| flat.by_ref().take(n).collect())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Derived streams are reproducible from the seed and distinct per
    /// (tag, index).
    #[test]
    fn derived_streams_replay_and_separate() {
        let seed = [7u8; 32];
        let draw = |tag, i| {
            let mut r = derived_stream(&seed, tag, i);
            [r.next_u64(), r.next_u64()]
        };
        assert_eq!(draw(TAG_SALT, 3), draw(TAG_SALT, 3));
        assert_ne!(draw(TAG_SALT, 3), draw(TAG_SALT, 4));
        assert_ne!(draw(TAG_SALT, 3), draw(TAG_BLIND, 3));
        let mut other = seed;
        other[0] ^= 1;
        let mut r = derived_stream(&other, TAG_SALT, 3);
        assert_ne!([r.next_u64(), r.next_u64()], draw(TAG_SALT, 3));
    }

    /// Offsets cancel over the run, not per shard, and replay from the seed.
    #[test]
    fn run_offsets_cancel_globally_only() {
        let seed = [9u8; 32];
        let d = run_terminal_offsets(&seed, &[5, 4, 4]);
        assert_eq!(d.iter().map(Vec::len).collect::<Vec<_>>(), [5, 4, 4]);
        let total: Challenge = d.iter().flatten().copied().sum();
        assert_eq!(total, Challenge::ZERO);
        for shard in &d {
            assert_ne!(shard.iter().copied().sum::<Challenge>(), Challenge::ZERO);
        }
        assert_eq!(d, run_terminal_offsets(&seed, &[5, 4, 4]));
        assert_ne!(fresh_run_seed(), fresh_run_seed());
    }
}
