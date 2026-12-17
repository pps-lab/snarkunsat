//! Fork tests: one statement proved as two shards under shared lookup challenges.
//!
//! The AIRs are upstream's `MulAirLookups` / `FibAirLookups` from `tests/simple.rs`, trimmed to
//! their global lookups: shard A sends every `(a, b)` row of a multiplication trace on bus
//! `MulFib`, shard B receives every `(left, right)` row of a Fibonacci trace with multiplicity 2.
//! Neither shard balances on its own; together they do.

#[path = "common/config.rs"]
#[allow(dead_code)]
mod config;

use core::borrow::Borrow;
use core::fmt::Debug;

use config::{Challenge, MyConfig, Val, make_config};
use p3_air::{Air, AirBuilder, BaseAir, PermutationAirBuilder, WindowAccess};
use p3_baby_bear::Poseidon2BabyBear;
use p3_batch_stark::proof::BatchProof;
use p3_batch_stark::{
    BatchShape, BatchTranscriptFailure, BatchVerificationError, BusLayout, BusLayoutError,
    Commitment, ProverData, ShardBinding, SharedLookupChallenges, StarkInstance,
    check_shared_multiplicity_height_bound, commit_main, prove_batch, prove_batch_shared,
    replay_shared_lookup_challenges, sample_shared_lookup_challenges, shard_binding, verify_batch,
    verify_batch_shared,
};
use p3_challenger::testing::seed_digest;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::{Count, InteractionBuilder, Lookups};
use p3_matrix::dense::RowMajorMatrix;
use p3_symmetric::{
    CryptographicHasher, PaddingFreeSponge, PseudoCompressionFunction, TruncatedPermutation,
};
use rand::SeedableRng;
use rand::rngs::SmallRng;

const BUS: &str = "MulFib";
const LOG_N: usize = 3;
const N: usize = 1 << LOG_N;

// --- AIRs (upstream's, global lookups only) ---

#[derive(Debug, Clone, Copy)]
struct FibRow<F> {
    left: F,
    right: F,
}

impl<F> Borrow<FibRow<F>> for [F] {
    fn borrow(&self) -> &FibRow<F> {
        debug_assert_eq!(self.len(), 2);
        let (prefix, rows, suffix) = unsafe { self.align_to::<FibRow<F>>() };
        debug_assert!(prefix.is_empty() && suffix.is_empty() && rows.len() == 1);
        &rows[0]
    }
}

/// Upstream's `FibAirLookups` with `is_global`: receives `(left, right)` with multiplicity 2.
///
/// Declares a preprocessed column (upstream's row index), so its shard has a preprocessed
/// commitment.
#[derive(Clone, Debug)]
struct FibReceiver;

impl<F: Field> BaseAir<F> for FibReceiver {
    fn width(&self) -> usize {
        2
    }

    fn num_public_values(&self) -> usize {
        3
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        Some(RowMajorMatrix::new(
            (0..N).map(|i| F::from_u64(i as u64)).collect(),
            1,
        ))
    }

    fn preprocessed_width(&self) -> usize {
        1
    }
}

impl<AB: PermutationAirBuilder + InteractionBuilder> Air<AB> for FibReceiver {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let pis = builder.public_values();
        let (a0, b0, x) = (pis[0], pis[1], pis[2]);
        let local: &FibRow<AB::Var> = main.current_slice().borrow();
        let next: &FibRow<AB::Var> = main.next_slice().borrow();

        let mut wf = builder.when_first_row();
        wf.assert_eq(local.left, a0);
        wf.assert_eq(local.right, b0);
        let mut wt = builder.when_transition();
        wt.assert_eq(local.right, next.left);
        wt.assert_eq(local.left + local.right, next.right);
        builder.when_last_row().assert_eq(local.right, x);

        builder.push_interaction(
            BUS,
            [local.left.into(), local.right.into()],
            Count::bounded(AB::Expr::from_u64(2), 2),
        );
    }
}

/// Upstream's `MulAirLookups` with `is_global` and two reps: sends `(a, b)` once per rep.
#[derive(Clone, Debug)]
struct MulSender;

const REPS: usize = 2;

impl<F> BaseAir<F> for MulSender {
    fn width(&self) -> usize {
        REPS * 3 + 1
    }
}

impl<AB: PermutationAirBuilder + InteractionBuilder> Air<AB> for MulSender {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        let next = main.next_slice();
        for rep in 0..REPS {
            let s = rep * 3;
            let (a, b, c) = (local[s], local[s + 1], local[s + 2]);
            builder.assert_eq(a * b, c);
            builder.when_transition().assert_eq(b, next[s]);
            builder.when_transition().assert_eq(a + b, next[s + 1]);
            builder.push_interaction(BUS, [a.into(), b.into()], -1);
        }
    }
}

/// A sender on the same bus with a one-element payload: only its lookups are ever used.
#[derive(Clone, Debug)]
struct NarrowSender;

impl<F> BaseAir<F> for NarrowSender {
    fn width(&self) -> usize {
        1
    }
}

impl<AB: PermutationAirBuilder + InteractionBuilder> Air<AB> for NarrowSender {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let a = main.current_slice()[0];
        builder.push_interaction(BUS, [a.into()], -1);
    }
}

/// A local lookup: only its lookups are ever used.
#[derive(Clone, Debug)]
struct LocalLookup;

impl<F> BaseAir<F> for LocalLookup {
    fn width(&self) -> usize {
        2
    }
}

impl<AB: PermutationAirBuilder + InteractionBuilder> Air<AB> for LocalLookup {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        builder.push_local_interaction(vec![
            (vec![local[0].into()], Count::bounded(AB::Expr::ONE, 1)),
            (vec![local[1].into()], Count::provided(-AB::Expr::ONE)),
        ]);
    }
}

/// Two buses declared out of name order, with different widths: only its lookups are ever used.
#[derive(Clone, Debug)]
struct TwoBuses;

impl<F> BaseAir<F> for TwoBuses {
    fn width(&self) -> usize {
        3
    }
}

impl<AB: PermutationAirBuilder + InteractionBuilder> Air<AB> for TwoBuses {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        builder.push_interaction("zz", [local[0].into()], -1);
        builder.push_interaction("aa", [local[0].into(), local[1].into(), local[2].into()], 1);
    }
}

#[derive(Clone, Debug)]
enum ShardAir {
    Fib(FibReceiver),
    Mul(MulSender),
}

impl<F: Field> BaseAir<F> for ShardAir {
    fn width(&self) -> usize {
        match self {
            Self::Fib(a) => <FibReceiver as BaseAir<F>>::width(a),
            Self::Mul(a) => <MulSender as BaseAir<F>>::width(a),
        }
    }

    fn num_public_values(&self) -> usize {
        match self {
            Self::Fib(a) => <FibReceiver as BaseAir<F>>::num_public_values(a),
            Self::Mul(a) => <MulSender as BaseAir<F>>::num_public_values(a),
        }
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        match self {
            Self::Fib(a) => <FibReceiver as BaseAir<F>>::preprocessed_trace(a),
            Self::Mul(a) => <MulSender as BaseAir<F>>::preprocessed_trace(a),
        }
    }

    fn preprocessed_width(&self) -> usize {
        match self {
            Self::Fib(a) => <FibReceiver as BaseAir<F>>::preprocessed_width(a),
            Self::Mul(a) => <MulSender as BaseAir<F>>::preprocessed_width(a),
        }
    }
}

impl<AB: PermutationAirBuilder + InteractionBuilder> Air<AB> for ShardAir
where
    AB::Var: Debug,
{
    fn eval(&self, builder: &mut AB) {
        match self {
            Self::Fib(a) => a.eval(builder),
            Self::Mul(a) => a.eval(builder),
        }
    }
}

fn fib_trace<F: PrimeField64>(n: usize) -> RowMajorMatrix<F> {
    let mut v = Vec::with_capacity(2 * n);
    let (mut a, mut b) = (F::ZERO, F::ONE);
    for _ in 0..n {
        v.extend([a, b]);
        (a, b) = (b, a + b);
    }
    RowMajorMatrix::new(v, 2)
}

/// Upstream's `mul_trace`.
fn mul_trace<F: Field>(rows: usize, reps: usize) -> RowMajorMatrix<F> {
    let w = reps * 3 + 1;
    let mut v = F::zero_vec(rows * w);
    for rep in 0..reps {
        let (mut a, mut b) = (F::ZERO, F::ONE);
        for i in 0..rows {
            let idx = i * w + rep * 3;
            v[idx] = a;
            v[idx + 1] = b;
            v[idx + 2] = a * b;
            if i != rows - 1 {
                v[i * w + w - 1] = b;
            }
            (a, b) = (b, a + b);
        }
    }
    RowMajorMatrix::new(v, w)
}

fn fib_public_values() -> Vec<Val> {
    let (mut a, mut b) = (0u64, 1u64);
    for _ in 0..N {
        (a, b) = (b, a + b);
    }
    vec![Val::ZERO, Val::ONE, Val::from_u64(a)]
}

// --- Shards ---

/// One shard: its AIRs, traces, public values, and keygen data.
struct Shard {
    airs: Vec<ShardAir>,
    traces: Vec<RowMajorMatrix<Val>>,
    public_values: Vec<Vec<Val>>,
    prover_data: ProverData<MyConfig>,
}

impl Shard {
    fn new(config: &MyConfig, air: ShardAir) -> Self {
        let (trace, public_values) = match &air {
            ShardAir::Fib(_) => (fib_trace(N), fib_public_values()),
            ShardAir::Mul(_) => (mul_trace(N, REPS), vec![]),
        };
        let airs = vec![air];
        let prover_data = ProverData::from_airs_and_degrees(config, &airs, &[LOG_N]).unwrap();
        Self {
            airs,
            traces: vec![trace],
            public_values: vec![public_values],
            prover_data,
        }
    }

    fn with_instances<R>(
        &self,
        f: impl FnOnce(&[StarkInstance<'_, MyConfig, ShardAir>]) -> R,
    ) -> R {
        let traces: Vec<&RowMajorMatrix<Val>> = self.traces.iter().collect();
        let instances = StarkInstance::new_multiple(&self.airs, &traces, &self.public_values);
        f(&instances)
    }

    fn commit_main(&self, config: &MyConfig) -> ShardBinding<MyConfig> {
        self.with_instances(|instances| commit_main(config, instances, &self.prover_data).unwrap())
    }

    fn prove_shared(
        &self,
        config: &MyConfig,
        shared: &SharedLookupChallenges<Challenge>,
    ) -> BatchProof<MyConfig> {
        self.with_instances(|instances| {
            prove_batch_shared(config, instances, &self.prover_data, shared).unwrap()
        })
    }

    fn binding(&self, config: &MyConfig, proof: &BatchProof<MyConfig>) -> ShardBinding<MyConfig> {
        shard_binding(
            config,
            &self.airs,
            proof,
            &self.public_values,
            &self.prover_data.common,
        )
        .unwrap()
    }

    fn verify_shared(
        &self,
        config: &MyConfig,
        proof: &BatchProof<MyConfig>,
        shared: &SharedLookupChallenges<Challenge>,
    ) -> Result<Challenge, BatchVerificationError<impl Debug>> {
        verify_batch_shared(
            config,
            &self.airs,
            proof,
            &self.public_values,
            &self.prover_data.common,
            shared,
        )
    }

    fn verify_standalone(
        &self,
        config: &MyConfig,
        proof: &BatchProof<MyConfig>,
    ) -> Result<(), BatchVerificationError<impl Debug>> {
        verify_batch(
            config,
            &self.airs,
            proof,
            &self.public_values,
            &self.prover_data.common,
        )
    }

    fn lookups(&self) -> &[Lookups<Val>] {
        &self.prover_data.common.lookups
    }
}

fn layout(shards: &[&Shard]) -> BusLayout {
    BusLayout::from_lookups(
        shards
            .iter()
            .flat_map(|s| s.lookups().iter().flat_map(|l| l.iter())),
    )
    .unwrap()
}

// --- The caller's side of the protocol: H and the RFC 6962 tree ---

type Perm = Poseidon2BabyBear<16>;
type Hash = PaddingFreeSponge<Perm, 16, 8, 8>;
type Compress = TruncatedPermutation<Perm, 2, 8, 16>;
type Digest = [Val; 8];

fn hash_and_compress() -> (Hash, Compress) {
    let perm = Perm::new_from_rng_128(&mut SmallRng::seed_from_u64(0x5348_5244));
    (Hash::new(perm.clone()), Compress::new(perm))
}

/// Flatten a Merkle-cap commitment: injective for a fixed cap height.
fn commitment_elements(commitment: &Commitment<MyConfig>) -> Vec<Val> {
    commitment.roots().iter().flatten().copied().collect()
}

fn binding_digest(hash: &Hash, binding: &ShardBinding<MyConfig>) -> Digest {
    hash.hash_iter(binding.to_field_elements(commitment_elements))
}

/// RFC 6962 left-balanced Merkle root: split at the largest power of two below the count.
fn merkle_root(compress: &Compress, leaves: &[Digest]) -> Digest {
    match leaves.len() {
        0 => panic!("no leaves"),
        1 => leaves[0],
        n => {
            let k = 1 << (usize::BITS - 1 - (n - 1).leading_zeros());
            compress.compress([
                merkle_root(compress, &leaves[..k]),
                merkle_root(compress, &leaves[k..]),
            ])
        }
    }
}

fn bindings_root(bindings: &[ShardBinding<MyConfig>]) -> Digest {
    let (hash, compress) = hash_and_compress();
    let digests: Vec<Digest> = bindings.iter().map(|b| binding_digest(&hash, b)).collect();
    merkle_root(&compress, &digests)
}

/// A full honest run: both shards proved under the pair drawn from their bindings.
struct Run {
    config: MyConfig,
    shards: [Shard; 2],
    bindings: Vec<ShardBinding<MyConfig>>,
    root: Digest,
    shared: SharedLookupChallenges<Challenge>,
    pow_witness: Val,
    proofs: Vec<BatchProof<MyConfig>>,
}

fn honest_run(config: MyConfig) -> Run {
    let shards = [
        Shard::new(&config, ShardAir::Mul(MulSender)),
        Shard::new(&config, ShardAir::Fib(FibReceiver)),
    ];
    let bindings: Vec<_> = shards.iter().map(|s| s.commit_main(&config)).collect();
    let root = bindings_root(&bindings);
    let layout = layout(&[&shards[0], &shards[1]]);
    let (shared, pow_witness) = sample_shared_lookup_challenges(&config, 2, &root, layout);
    let proofs = shards
        .iter()
        .map(|s| s.prove_shared(&config, &shared))
        .collect();
    Run {
        config,
        shards,
        bindings,
        root,
        shared,
        pow_witness,
        proofs,
    }
}

/// The verifier's side: rebuild the bindings, the root and the pair from the proofs alone,
/// check each shard, and return the per-shard terminal sums.
fn verify_run(run: &Run, num_shards: usize, root: &[Val]) -> Vec<Challenge> {
    let config = &run.config;
    let bindings: Vec<_> = run
        .shards
        .iter()
        .zip(&run.proofs)
        .map(|(s, p)| s.binding(config, p))
        .collect();
    assert_eq!(bindings_root(&bindings), run.root);
    let layout = layout(&[&run.shards[0], &run.shards[1]]);
    let shared =
        replay_shared_lookup_challenges(config, num_shards, root, layout, run.pow_witness).unwrap();
    run.shards
        .iter()
        .zip(&run.proofs)
        .map(|(s, p)| s.verify_shared(config, p, &shared).unwrap())
        .collect()
}

// --- Tests ---

#[test]
fn two_shards_balance_only_jointly() {
    let run = honest_run(make_config(7));

    let sums = verify_run(&run, 2, &run.root);
    assert_ne!(sums[0], Challenge::ZERO, "shard A does not balance alone");
    assert_ne!(sums[1], Challenge::ZERO, "shard B does not balance alone");
    assert_eq!(
        sums[0] + sums[1],
        Challenge::ZERO,
        "the shards balance jointly"
    );

    // A shard proof grinds nothing in its lookup phase.
    assert!(run.proofs.iter().all(|p| p.lookup_pow_witness.is_none()));
    // The cross-shard bound holds for these heights.
    check_shared_multiplicity_height_bound(run.shards.iter().map(|s| (s.lookups(), &[N][..])))
        .unwrap();
}

#[test]
fn the_proof_binding_is_the_committed_binding_and_recommit_is_bit_identical() {
    let run = honest_run(make_config(8));
    for (i, shard) in run.shards.iter().enumerate() {
        // Phase 1 run twice commits to the same traces bit for bit.
        assert_eq!(shard.commit_main(&run.config), run.bindings[i]);
        // Phase 2's recommitment is what the proof carries.
        let from_proof = shard.binding(&run.config, &run.proofs[i]);
        assert_eq!(from_proof, run.bindings[i]);
        assert_eq!(
            from_proof.to_field_elements(commitment_elements),
            run.bindings[i].to_field_elements(commitment_elements),
        );
    }
    // The Fibonacci shard carries a preprocessed commitment; the multiplication shard does not.
    assert!(run.bindings[0].preprocessed_commitment.is_none());
    assert!(run.bindings[1].preprocessed_commitment.is_some());
}

#[test]
fn the_binding_encoding_is_tagged_and_separates_bindings() {
    let run = honest_run(make_config(9));
    let a = run.bindings[0].to_field_elements(commitment_elements);
    let b = run.bindings[1].to_field_elements(commitment_elements);
    assert_eq!(a[0], Val::from_u32(u32::from_be_bytes(*b"SBND")));
    assert_eq!(a[1], Val::ONE);
    assert_ne!(a, b);

    // Every field reaches the encoding.
    let mut tampered = run.bindings[1].clone();
    tampered.public_values[0][2] += Val::ONE;
    assert_ne!(tampered.to_field_elements(commitment_elements), b);
    let mut tampered = run.bindings[1].clone();
    tampered.degree_bits[0] += 1;
    assert_ne!(tampered.to_field_elements(commitment_elements), b);
    let mut tampered = run.bindings[1].clone();
    tampered.preprocessed_commitment = None;
    assert_ne!(tampered.to_field_elements(commitment_elements), b);
    let mut tampered = run.bindings[1].clone();
    tampered.shape.ood_pow_bits += 1;
    assert_ne!(tampered.to_field_elements(commitment_elements), b);
}

#[test]
fn a_shard_proof_is_rejected_by_verify_batch() {
    let run = honest_run(make_config(10));
    for (shard, proof) in run.shards.iter().zip(&run.proofs) {
        // As carried: a lookup batch with no lookup witness.
        assert!(matches!(
            shard.verify_standalone(&run.config, proof),
            Err(BatchVerificationError::Transcript(
                BatchTranscriptFailure::MissingLookupPowWitness { .. }
            ))
        ));
    }

    // With the canonical zero-difficulty witness added, the standalone transcript still differs.
    let mut proof = run.shards[0].prove_shared(&run.config, &run.shared);
    proof.lookup_pow_witness = Some(Val::ZERO);
    assert!(
        run.shards[0]
            .verify_standalone(&run.config, &proof)
            .is_err()
    );
}

#[test]
fn a_standalone_proof_is_rejected_by_verify_batch_shared() {
    let config = make_config(11);
    // One balanced batch holding both AIRs, proved and verified the upstream way.
    let airs = vec![ShardAir::Mul(MulSender), ShardAir::Fib(FibReceiver)];
    let traces = [mul_trace::<Val>(N, REPS), fib_trace::<Val>(N)];
    let public_values = vec![vec![], fib_public_values()];
    let prover_data = ProverData::from_airs_and_degrees(&config, &airs, &[LOG_N, LOG_N]).unwrap();
    let trace_refs: Vec<_> = traces.iter().collect();
    let instances = StarkInstance::new_multiple(&airs, &trace_refs, &public_values);
    let mut proof = prove_batch(&config, &instances, &prover_data).unwrap();
    let common = &prover_data.common;
    verify_batch(&config, &airs, &proof, &public_values, common).unwrap();

    let layout = BusLayout::from_lookups(common.lookups.iter().flat_map(|l| l.iter())).unwrap();
    let binding = shard_binding(&config, &airs, &proof, &public_values, common).unwrap();
    let root = bindings_root(&[binding]);
    let (shared, _) = sample_shared_lookup_challenges(&config, 1, &root, layout);

    // As carried: a lookup witness, which a shard transcript has no step for.
    assert!(matches!(
        verify_batch_shared(&config, &airs, &proof, &public_values, common, &shared),
        Err(BatchVerificationError::Transcript(
            BatchTranscriptFailure::UnexpectedLookupPowWitness
        ))
    ));
    // Without it, the shard transcript still differs.
    proof.lookup_pow_witness = None;
    assert!(verify_batch_shared(&config, &airs, &proof, &public_values, common, &shared).is_err());
}

#[test]
fn a_wrong_shared_pair_is_rejected() {
    let run = honest_run(make_config(12));
    let wrong_alpha = SharedLookupChallenges {
        alpha: run.shared.alpha + Challenge::ONE,
        ..run.shared.clone()
    };
    let wrong_beta = SharedLookupChallenges {
        beta: run.shared.beta + Challenge::ONE,
        ..run.shared.clone()
    };
    for (shard, proof) in run.shards.iter().zip(&run.proofs) {
        assert!(
            shard
                .verify_shared(&run.config, proof, &wrong_alpha)
                .is_err()
        );
        assert!(
            shard
                .verify_shared(&run.config, proof, &wrong_beta)
                .is_err()
        );
    }
}

#[test]
fn a_wrong_root_or_shard_count_redraws_a_pair_the_proofs_reject() {
    let run = honest_run(make_config(13));
    let layout = layout(&[&run.shards[0], &run.shards[1]]);
    let replay = |num_shards: usize, root: &[Val]| {
        replay_shared_lookup_challenges(&run.config, num_shards, root, layout.clone(), Val::ZERO)
            .unwrap()
    };
    assert_eq!(replay(2, &run.root), run.shared);

    let mut wrong_root = run.root;
    wrong_root[0] += Val::ONE;
    // Shards in the other order give another root.
    let swapped_root = bindings_root(&[run.bindings[1].clone(), run.bindings[0].clone()]);
    for shared in [
        replay(3, &run.root),
        replay(1, &run.root),
        replay(2, &wrong_root),
        replay(2, &swapped_root),
    ] {
        assert_ne!(shared.alpha, run.shared.alpha);
        assert_ne!(shared.beta, run.shared.beta);
        for (shard, proof) in run.shards.iter().zip(&run.proofs) {
            assert!(shard.verify_shared(&run.config, proof, &shared).is_err());
        }
    }
}

#[test]
fn the_shared_pair_is_ground_once_at_the_lookup_difficulty() {
    let config = make_config(14).with_lookup_proof_of_work_bits(8);
    let run = honest_run(config);
    let sums = verify_run(&run, 2, &run.root);
    assert_eq!(sums[0] + sums[1], Challenge::ZERO);
    assert!(run.proofs.iter().all(|p| p.lookup_pow_witness.is_none()));

    let layout = layout(&[&run.shards[0], &run.shards[1]]);
    let err = replay_shared_lookup_challenges(
        &run.config,
        2,
        &run.root,
        layout.clone(),
        run.pow_witness + Val::ONE,
    )
    .unwrap_err();
    assert_eq!(
        err,
        BatchTranscriptFailure::SharedLookupPowWitness { bits: 8 }
    );

    // At zero bits the witness is pinned to zero.
    let free = make_config(14);
    let (_, witness) = sample_shared_lookup_challenges(&free, 2, &run.root, layout.clone());
    assert_eq!(witness, Val::ZERO);
    let err = replay_shared_lookup_challenges(&free, 2, &run.root, layout, Val::ONE).unwrap_err();
    assert_eq!(
        err,
        BatchTranscriptFailure::NonCanonicalSharedLookupPowWitness
    );
}

#[test]
fn the_shared_transcript_has_its_own_seed() {
    type EF = Challenge;
    let mut shape = BatchShape {
        trace_widths: vec![2, 7],
        public_value_counts: vec![3, 0],
        preprocessed_widths: vec![1, 0],
        has_preprocessed_commitment: true,
        num_lookup_instances: 2,
        lookup_pow_bits: 0,
        has_randomization_commitment: false,
        ood_pow_bits: 0,
    };
    assert_ne!(
        seed_digest(&shape.domain_separator::<Val, EF>()),
        seed_digest(&shape.shared_domain_separator::<Val, EF>()),
    );
    // Also when the batch declares no lookup.
    shape.num_lookup_instances = 0;
    assert_ne!(
        seed_digest(&shape.domain_separator::<Val, EF>()),
        seed_digest(&shape.shared_domain_separator::<Val, EF>()),
    );
}

#[test]
fn the_bus_layout_rejects_local_buses_and_width_mismatches() {
    let local = Lookups::<Val>::from_air::<Challenge, _>(&LocalLookup);
    assert_eq!(
        BusLayout::from_lookups(local.iter()),
        Err(BusLayoutError::LocalLookup)
    );

    let wide = Lookups::<Val>::from_air::<Challenge, _>(&FibReceiver);
    let narrow = Lookups::<Val>::from_air::<Challenge, _>(&NarrowSender);
    assert_eq!(
        BusLayout::from_lookups(wide.iter().chain(narrow.iter())),
        Err(BusLayoutError::BusWidthMismatch {
            bus: BUS.into(),
            expected: 2,
            actual: 1,
        })
    );

    let layout = BusLayout::from_lookups(wide.iter()).unwrap();
    assert_eq!(layout.buses().collect::<Vec<_>>(), vec![(BUS, 2)]);
    assert_eq!(layout.max_message_width(), 2);
}

#[test]
fn the_bus_layout_numbers_buses_by_name_with_one_width() {
    let two = Lookups::<Val>::from_air::<Challenge, _>(&TwoBuses);
    let wide = Lookups::<Val>::from_air::<Challenge, _>(&FibReceiver);
    // Declaration order does not matter: buses are sorted by name.
    let layout = BusLayout::from_lookups(two.iter().chain(wide.iter())).unwrap();
    let reversed = BusLayout::from_lookups(wide.iter().chain(two.iter())).unwrap();
    assert_eq!(layout, reversed);
    assert_eq!(
        layout.buses().collect::<Vec<_>>(),
        vec![(BUS, 2), ("aa", 3), ("zz", 1)]
    );
    assert_eq!(layout.num_buses(), 3);
    // The widest payload over the whole layout, not over any one shard.
    assert_eq!(layout.max_message_width(), 3);
}

#[test]
fn the_multiplicity_bound_is_taken_across_shards() {
    let config = make_config(15);
    let shard = Shard::new(&config, ShardAir::Fib(FibReceiver));
    // Weight 2 at height 2^29 is below BabyBear's p on its own, but not twice over.
    let heights = [1usize << 29];
    check_shared_multiplicity_height_bound([(shard.lookups(), &heights[..])]).unwrap();
    assert!(
        check_shared_multiplicity_height_bound([
            (shard.lookups(), &heights[..]),
            (shard.lookups(), &heights[..]),
        ])
        .is_err()
    );
}
