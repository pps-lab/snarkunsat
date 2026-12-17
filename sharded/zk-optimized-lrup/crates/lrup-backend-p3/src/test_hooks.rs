//! Test-only hooks (feature `test-hooks`, enabled by this crate's own
//! dev-dependency; never in a release build of the CLI).
//!
//! [`CapPadMmcs`] wraps every MMCS of both configs. Disarmed it is a pure
//! pass-through. Armed with [`pad_commits`], it appends one extra digest to
//! the cap of selected `commit` calls *before* the prover observes them, so
//! prover and verifier transcripts agree on the padded cap — the only way to
//! build a certificate that exercises the cap-size gap (appending a root to a
//! finished certificate changes every later challenge and fails anyway).
//!
//! [`with_logup_rows_bits`] lowers the sharded verifier's LogUp size cap.
//! [`without_hidden_check`] switches off the hidden-openings shape check
//! (`hiding_shape.rs`).
//!
//! [`zk_batch`] / [`prove_zk_batch`] split `prove_parts_zk` at the terminal
//! mask, so `tests/zk_terminals.rs` can choose the
//! offsets, tamper with the mask columns, and replay the transcript.
//!
//! Sharded ZK (`zk_sharded.rs`): [`with_perturbed_offsets`] breaks the
//! global zero sum of the terminal-mask offsets, [`with_phase2_seed_divergence`]
//! proves one shard's phase 2 under another seed, and [`zk_shard_batch`]
//! rebuilds a shard's honest batch (for recomputing its bus sums).
//!
//! The hook state is process-global, so test binaries that arm it must run
//! their tests serially (see `tests/cap_size.rs`).

use std::collections::BTreeSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};

use p3_commit::{BatchOpening, BatchOpeningRef, Mmcs};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{Dimensions, Matrix};

use p3_matrix::dense::RowMajorMatrix;

use crate::config::{Cap, Challenge, DIGEST_ELEMS, Val};
use lrup_trace::Trace;

use crate::{ShardSpec, ZkCertificate};
use lrup_shard::ZkCaps;

pub use crate::air::ZkProofAir;
pub use crate::zk_config::{TERMINAL_MASK_WIDTH, ZkConfig, make_zk_verifier_config};
use crate::air::LrupProofAir;

/// A commitment root.
pub type Digest = [Val; DIGEST_ELEMS];

enum Mode {
    Off,
    Record(Vec<Digest>),
    Pad(BTreeSet<usize>),
}

struct Hook {
    mode: Mode,
    calls: usize,
}

static HOOK: Mutex<Hook> = Mutex::new(Hook {
    mode: Mode::Off,
    calls: 0,
});

static CAP_CHECK_DISABLED: AtomicBool = AtomicBool::new(false);
static HIDDEN_CHECK_DISABLED: AtomicBool = AtomicBool::new(false);

/// `0`: no override (the real [`crate::LOGUP_ROWS_BITS`]).
static LOGUP_ROWS_BITS_OVERRIDE: AtomicU32 = AtomicU32::new(0);

fn set_mode(mode: Mode) -> Mode {
    let mut hook = HOOK.lock().unwrap();
    hook.calls = 0;
    std::mem::replace(&mut hook.mode, mode)
}

/// Run `f`, returning the first root of every MMCS `commit` it made, in call
/// order.
pub fn record_commits<R>(f: impl FnOnce() -> R) -> (R, Vec<Digest>) {
    set_mode(Mode::Record(Vec::new()));
    let r = f();
    match set_mode(Mode::Off) {
        Mode::Record(roots) => (r, roots),
        _ => unreachable!(),
    }
}

/// Run `f` with one extra digest appended to the cap of each `commit` call
/// whose 0-based index is in `calls`.
pub fn pad_commits<R>(calls: &[usize], f: impl FnOnce() -> R) -> R {
    set_mode(Mode::Pad(calls.iter().copied().collect()));
    let r = f();
    set_mode(Mode::Off);
    r
}

/// Run `f` with the verifier's cap-size check switched off.
pub fn without_cap_check<R>(f: impl FnOnce() -> R) -> R {
    CAP_CHECK_DISABLED.store(true, Ordering::SeqCst);
    let r = f();
    CAP_CHECK_DISABLED.store(false, Ordering::SeqCst);
    r
}

pub(crate) fn cap_check_disabled() -> bool {
    CAP_CHECK_DISABLED.load(Ordering::SeqCst)
}

/// Run `f` with the hidden-openings shape check (`hiding_shape.rs`) off.
/// Process-global, like [`without_cap_check`].
pub fn without_hidden_check<R>(f: impl FnOnce() -> R) -> R {
    HIDDEN_CHECK_DISABLED.store(true, Ordering::SeqCst);
    let r = f();
    HIDDEN_CHECK_DISABLED.store(false, Ordering::SeqCst);
    r
}

pub(crate) fn hidden_check_disabled() -> bool {
    HIDDEN_CHECK_DISABLED.load(Ordering::SeqCst)
}

/// Run `f` with the LogUp size cap lowered to `2^bits`, so that a small
/// honest certificate can stand in for one past the real cap (2^55 lookup
/// occurrences is out of reach of any test). Process-global: a test binary
/// that uses it must not verify anything else concurrently.
pub fn with_logup_rows_bits<R>(bits: u32, f: impl FnOnce() -> R) -> R {
    assert!(bits > 0, "0 means no override");
    LOGUP_ROWS_BITS_OVERRIDE.store(bits, Ordering::SeqCst);
    let r = f();
    LOGUP_ROWS_BITS_OVERRIDE.store(0, Ordering::SeqCst);
    r
}

pub(crate) fn logup_rows_bits() -> u32 {
    match LOGUP_ROWS_BITS_OVERRIDE.load(Ordering::SeqCst) {
        0 => crate::LOGUP_ROWS_BITS,
        bits => bits,
    }
}

pub(crate) const fn wrap<M>(inner: M) -> CapPadMmcs<M> {
    CapPadMmcs(inner)
}

/// Pass-through MMCS whose `commit` can append an extra root (see module docs).
#[derive(Clone)]
pub struct CapPadMmcs<M>(M);

impl<M: Mmcs<Val, Commitment = Cap>> Mmcs<Val> for CapPadMmcs<M> {
    type ProverData<Mat> = M::ProverData<Mat>;
    type Commitment = Cap;
    type Proof = M::Proof;
    type Error = M::Error;

    fn commit<Mat: Matrix<Val>>(&self, inputs: Vec<Mat>) -> (Cap, Self::ProverData<Mat>) {
        let (cap, data) = self.0.commit(inputs);
        let mut hook = HOOK.lock().unwrap();
        let call = hook.calls;
        hook.calls += 1;
        let cap = match &mut hook.mode {
            Mode::Off => cap,
            Mode::Record(roots) => {
                roots.push(cap.roots()[0]);
                cap
            }
            Mode::Pad(calls) if calls.contains(&call) => {
                // Any digest works: the verifier never opens against it.
                let extra = cap.roots()[0].map(|x| x + Val::ONE);
                let mut roots = cap.into_roots();
                roots.push(extra);
                Cap::new(roots)
            }
            Mode::Pad(_) => cap,
        };
        (cap, data)
    }

    fn open_batch<Mat: Matrix<Val>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<Mat>,
    ) -> BatchOpening<Val, Self> {
        let (values, proof) = self.0.open_batch(index, prover_data).unpack();
        BatchOpening::new(values, proof)
    }

    fn get_matrices<'a, Mat: Matrix<Val>>(
        &self,
        prover_data: &'a Self::ProverData<Mat>,
    ) -> Vec<&'a Mat> {
        self.0.get_matrices(prover_data)
    }

    fn verify_batch(
        &self,
        commit: &Cap,
        dimensions: &[Dimensions],
        index: usize,
        batch_opening: BatchOpeningRef<'_, Val, Self>,
    ) -> Result<(), Self::Error> {
        let (values, proof) = batch_opening.unpack();
        self.0
            .verify_batch(commit, dimensions, index, BatchOpeningRef::new(values, proof))
    }
}

/// `prove_parts_zk`'s batch for explicit terminal-mask `offsets` (batch
/// order, one per table): the masked AIRs, the five main traces (offsets in
/// their last [`TERMINAL_MASK_WIDTH`] columns) and the public values;
/// T_input at its default height. Input clause ids are `1..=n`.
pub fn zk_batch(
    clauses: &[Vec<i32>],
    trace: &Trace,
    id_end: u32,
    offsets: &[Challenge],
) -> (Vec<ZkProofAir>, Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let height = crate::zk::zk_input_height(clauses, None);
    crate::zk::zk_batch(clauses, trace, id_end, height, offsets)
}

/// Prove a (possibly tampered) [`zk_batch`] exactly as `prove_parts_zk`
/// does, under a fresh formula opening.
pub fn prove_zk_batch(
    airs: &[ZkProofAir],
    traces: &[RowMajorMatrix<Val>],
    pvs: &[Vec<Val>],
    id_end: u32,
) -> (ZkCertificate, crate::FormulaOpening) {
    let opening = crate::FormulaOpening::fresh();
    let cert = crate::zk::prove_zk_batch(airs, traces, pvs, id_end, &opening).0;
    (cert, opening)
}

/// Replace T_input (`airs[0]`, a [`zk_batch`]'s) by the same constraints
/// over a forged skeleton: `forge` edits the honest skeleton, row-major with
/// `lrup_air::input_zk::cols::PREPROCESSED_WIDTH` canonical `u64`s per row.
pub fn forge_input_skeleton(airs: &mut [ZkProofAir], forge: impl FnOnce(&mut Vec<u64>)) {
    use p3_air::BaseAir;
    use p3_field::PrimeField64;
    let LrupProofAir::ZkInput(input) = &airs[0].inner else {
        panic!("airs[0] is not the ZK T_input");
    };
    let honest: RowMajorMatrix<Val> = BaseAir::<Val>::preprocessed_trace(input).expect("prover AIR");
    let mut skeleton: Vec<u64> = honest.values.iter().map(|v| v.as_canonical_u64()).collect();
    forge(&mut skeleton);
    let forged = crate::air::ForgedInputAir {
        air: input.clone(),
        skeleton: std::sync::Arc::new(skeleton),
    };
    airs[0].inner = LrupProofAir::ForgedInput(forged);
}

/// `usize::MAX`: hook off.
static PERTURB_OFFSETS_SHARD: AtomicUsize = AtomicUsize::new(usize::MAX);
static DIVERGE_PHASE2_SHARD: AtomicUsize = AtomicUsize::new(usize::MAX);

/// Resets a shard hook when dropped, so a panicking `f` disarms it too.
struct Disarm(&'static AtomicUsize);

impl Drop for Disarm {
    fn drop(&mut self) {
        self.0.store(usize::MAX, Ordering::SeqCst);
    }
}

fn armed(hook: &'static AtomicUsize) -> Option<usize> {
    match hook.load(Ordering::SeqCst) {
        usize::MAX => None,
        s => Some(s),
    }
}

/// Run `f` with the sharded ZK prover adding 1 to the first terminal-mask
/// offset of shard `shard` (in both phases, so the commitments still
/// replay): the offsets no longer sum to zero over the run.
pub fn with_perturbed_offsets<R>(shard: usize, f: impl FnOnce() -> R) -> R {
    PERTURB_OFFSETS_SHARD.store(shard, Ordering::SeqCst);
    let _disarm = Disarm(&PERTURB_OFFSETS_SHARD);
    f()
}

pub(crate) fn perturbed_offsets_shard() -> Option<usize> {
    armed(&PERTURB_OFFSETS_SHARD)
}

/// Run `f` with the sharded ZK prover deriving shard `shard`'s phase-2
/// config from a different run seed than its phase-1 config: the recommit
/// diverges and the prover's assertion must trip.
pub fn with_phase2_seed_divergence<R>(shard: usize, f: impl FnOnce() -> R) -> R {
    DIVERGE_PHASE2_SHARD.store(shard, Ordering::SeqCst);
    let _disarm = Disarm(&DIVERGE_PHASE2_SHARD);
    f()
}

pub(crate) fn phase2_divergent_shard() -> Option<usize> {
    armed(&DIVERGE_PHASE2_SHARD)
}

/// Shard `i` of the prover's shards `specs` (original line ranges) as a
/// sharded-ZK batch, exactly as the prover builds it: masked AIRs, main
/// traces at the caps over the renumbered ids with `offsets` (one per table
/// of the shard) in their mask columns, public values. Input clause ids
/// `1..=n`.
pub fn zk_shard_batch(
    clauses: &[Vec<i32>],
    specs: &[ShardSpec],
    i: usize,
    caps: &ZkCaps,
    input_height: usize,
    trace: &Trace,
    offsets: &[Challenge],
) -> (Vec<ZkProofAir>, Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>) {
    let (zk_specs, ids) = crate::zk_sharded::zk_private_layout(specs, caps, input_height);
    crate::zk_sharded::zk_shard_batch(
        clauses,
        &specs[i],
        &zk_specs[i],
        &ids,
        caps,
        input_height,
        trace,
        offsets,
    )
}
