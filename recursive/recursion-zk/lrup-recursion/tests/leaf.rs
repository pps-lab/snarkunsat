//! The leaf circuit (`lrup_recursion::leaf`) on the
//! K = 2 and K = 5 fixtures.
//!
//! - Shape: one circuit per `LeafShape`, built from a reference proof and reused for every
//!   shard of that shape; a proof of another shape is refused before execution, and when packed
//!   anyway, the circuit rejects it.
//! - Query PoW: the leaf verifies at lrup's 22 bits; the in-circuit check rejects a witness
//!   that passes 21 bits but not 22.
//! - Outputs: every shard's Statement equals the native (`verify_sharded_parts`) and golden
//!   values; the id range and `is_final` checks; the Const/Public aliasing hazard.
//! - Negatives: each tamper is rejected at execution.
//! - Ignored: one leaf proved under `FriParams::recursion_from_env()` (default
//!   `RECURSION_PROVISIONAL`; set `LRUP_RECURSION_PRESET=rate-1/8` for the other preset) and
//!   verified natively against its expected Statement, with measurements:
//!
//! ```sh
//! cargo test --locked --release --test leaf -- --ignored --nocapture --test-threads=1
//! ```

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

use lrup_backend_p3::{ShardSpec, ShardedCertificate, ShardedVerification, verify_sharded_parts};
use lrup_recursion::config::{
    Challenger, D3Config, DIGEST, EF, F, FriParams, PERM, inner_common, inner_proof,
};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::golden::{Golden, GoldenFile};
use lrup_recursion::leaf::{
    LeafCircuit, LeafOutputs, LeafRunError, LeafShape, LeafWitness, MAX_ID_BITS, ShapeError,
    assert_id_range, check_single_source, leaf_bus_layout, statement_values,
};
use lrup_recursion::mono::{TABLE_PACKING, prove_layer, prove_layer_with_statement};
use lrup_recursion::shard::shard_query_paths;
use lrup_recursion::statement::{ShardStatement, shard_statements, statement_bus_layout};
use p3_batch_stark::{
    BatchProof, BusLayout, CommonData, SharedLookupChallenges, verify_batch_shared,
};
use p3_challenger::{CanObserve, CanSampleBits, GrindingChallenger};
use p3_circuit::CircuitBuilder;
use p3_circuit::ops::{NpoTypeId, Poseidon2Trace};
use p3_circuit::tables::Traces;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_recursion::pcs::FriQueryPaths;
use p3_recursion::traits::RecursiveChallenger;
use p3_recursion::{CircuitChallenger, FriRecursionConfig, Poseidon2Config};
use p3_uni_stark::StarkGenericConfig;

/// One sharded fixture, verified natively, with its golden file.
struct Fixture {
    fixture: Hole7,
    statements: Vec<ShardStatement>,
    layout: BusLayout,
    native: ShardedVerification,
    golden: GoldenFile,
}

impl Fixture {
    fn load(fixture: Hole7) -> Self {
        let cert = sharded(fixture);
        let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
        let input_id_start = input.id_start as usize - input.clauses.len();
        let native = verify_sharded_parts(&input.clauses, input_id_start, &cert).unwrap();
        let statements = shard_statements(&input, &cert).unwrap();
        let layout = statement_bus_layout(&input).unwrap();
        let golden =
            GoldenFile::parse(&std::fs::read_to_string(Golden::path(fixture)).unwrap()).unwrap();
        Self {
            fixture,
            statements,
            layout,
            native,
            golden,
        }
    }

    fn num_shards(&self) -> usize {
        self.statements.len()
    }

    fn spec(&self, i: usize) -> ShardSpec {
        self.native.shards[i].spec
    }

    fn shared(&self) -> SharedLookupChallenges<EF> {
        SharedLookupChallenges {
            alpha: self.native.alpha,
            beta: self.native.beta,
            layout: self.layout.clone(),
        }
    }

    /// Shard `i`'s proof (freshly decoded, so tests may tamper with it) and its statement's
    /// common data.
    fn shard(&self, i: usize) -> (BatchProof<D3Config>, CommonData<D3Config>) {
        let mut cert = sharded(self.fixture);
        let proof = cert.shards.swap_remove(i).batch_proof;
        let common = inner_common(self.statements[i].common(&proof.degree_bits));
        (inner_proof(proof), common)
    }

    /// Shard `i`'s shape, from its own proof (the tests' reference proofs).
    fn shape(&self, i: usize) -> LeafShape {
        LeafShape::from_reference(self.shard(i).0, self.spec(i).with_input).unwrap()
    }

    fn paths(&self, i: usize) -> Vec<FriQueryPaths<F, DIGEST>> {
        let (proof, common) = self.shard(i);
        let st = &self.statements[i];
        shard_query_paths(
            &D3Config::lrup_inner(),
            &st.airs,
            &st.public_values,
            &proof,
            &common,
            &self.shared(),
        )
        .unwrap()
    }

    /// The outputs shard `i`'s leaf must produce: the native verifier's values, which the golden
    /// file also records.
    fn expected(&self, i: usize, common: &CommonData<D3Config>) -> LeafOutputs {
        let native = &self.native.shards[i];
        let key = |k: &str| format!("shard.{i}.{k}");
        assert_eq!(
            self.golden.digest(&key("binding_digest")),
            Some(native.binding_digest)
        );
        assert_eq!(
            self.golden.ext(&key("terminal_sum")),
            Some(native.terminal_sum)
        );
        assert_eq!(self.golden.ext("alpha"), Some(self.native.alpha));
        assert_eq!(self.golden.ext("beta"), Some(self.native.beta));
        let spec = native.spec;
        let roots = common.preprocessed.as_ref().unwrap().commitment.roots();
        assert_eq!(roots.len(), 1);
        LeafOutputs {
            binding_digest: native.binding_digest,
            alpha: self.native.alpha,
            beta: self.native.beta,
            terminal_sum: native.terminal_sum,
            id_start: spec.id_start,
            id_end: spec.id_end,
            is_final: spec.is_final,
            with_input: spec.with_input,
            preprocessed_root: roots[0],
        }
    }
}

fn sharded(fixture: Hole7) -> ShardedCertificate {
    fixture.load().unwrap().into_sharded().unwrap()
}

fn inner() -> D3Config {
    D3Config::lrup_inner()
}

/// Run shard `i` of `fx` through `leaf` with an honest witness, changed by `change`.
fn run_shard(
    fx: &Fixture,
    leaf: &LeafCircuit,
    i: usize,
    proof: &BatchProof<D3Config>,
    common: &CommonData<D3Config>,
    paths: &[FriQueryPaths<F, DIGEST>],
    change: impl FnOnce(&mut ShardSpec, &mut (EF, EF)),
) -> Result<Traces<EF>, LeafRunError> {
    let mut spec = fx.spec(i);
    let mut shared = (fx.native.alpha, fx.native.beta);
    change(&mut spec, &mut shared);
    leaf.run(&LeafWitness {
        proof,
        spec,
        shared,
        preprocessed_commitment: &common.preprocessed.as_ref().unwrap().commitment,
        query_paths: paths,
    })
}

/// The leaf's bus layout (built from the AIRs alone) is the statement's.
#[test]
fn leaf_bus_layout_is_the_statements() {
    let fx = Fixture::load(Hole7::K2);
    let leaf: Vec<_> = leaf_bus_layout()
        .buses()
        .map(|(n, w)| (n.to_owned(), w))
        .collect();
    let statement: Vec<_> = fx.layout.buses().map(|(n, w)| (n.to_owned(), w)).collect();
    assert_eq!(leaf, statement);
}

/// Every shard of K = 2 and K = 5 through one circuit per distinct shape: its Statement equals
/// the native and golden values. K = 5's capped shards 1..=4 (middle and final) share one shape.
#[test]
fn every_shard_matches_native_and_golden() {
    for fixture in [Hole7::K2, Hole7::K5] {
        let fx = Fixture::load(fixture);
        let mut circuits: Vec<LeafCircuit> = Vec::new();
        let mut total = EF::ZERO;
        for i in 0..fx.num_shards() {
            let (proof, common) = fx.shard(i);
            let shape = fx.shape(i);
            let leaf = match circuits.iter().position(|c| *c.shape() == shape) {
                Some(at) => &circuits[at],
                None => {
                    let start = Instant::now();
                    let leaf = LeafCircuit::build(&inner(), &shape).expect("the leaf builds");
                    eprintln!(
                        "{fixture:?}: circuit for {shape:?} built in {:.2?}",
                        start.elapsed()
                    );
                    circuits.push(leaf);
                    circuits.last().unwrap()
                }
            };
            let paths = fx.paths(i);
            let traces = run_shard(&fx, leaf, i, &proof, &common, &paths, |_, _| {})
                .unwrap_or_else(|e| panic!("{fixture:?} shard {i}: {e}"));
            let statement = statement_values(&traces).expect("the leaf has a Statement");
            let expected = fx.expected(i, &common);
            assert_eq!(statement, expected.to_statement(), "{fixture:?} shard {i}");
            assert_eq!(
                LeafOutputs::from_statement(&statement),
                Some(expected.clone())
            );
            if let Some(fixed) = leaf.fixed_preprocessed() {
                assert_eq!(fixed.roots()[0], expected.preprocessed_root);
            }
            total += expected.terminal_sum;
        }
        assert_eq!(total, EF::ZERO, "{fixture:?}: the terminals cancel");
        assert_eq!(
            circuits.len(),
            2,
            "{fixture:?}: shard 0 and one other shape"
        );
    }
}

/// A proof of another shape is refused before execution; packed anyway, the circuit rejects it.
#[test]
fn wrong_shape_is_refused() {
    let k5 = Fixture::load(Hole7::K5);
    let i = 2;
    let leaf = LeafCircuit::build(&inner(), &k5.shape(i)).unwrap();

    // K = 2's last shard: no T_input like K5 shard 2, but its tables padded to their own powers
    // of two, so other degree bits and FRI rounds.
    let k2 = Fixture::load(Hole7::K2);
    let (proof, common) = k2.shard(1);
    let paths = k2.paths(1);
    let e = run_shard(&k2, &leaf, 1, &proof, &common, &paths, |_, _| {}).unwrap_err();
    assert!(
        matches!(e, LeafRunError::Shape(ShapeError::Mismatch(_))),
        "{e}"
    );
    eprintln!("K2 shard 1 into the K5 middle-shard leaf: {e}");
    let witness = LeafWitness {
        proof: &proof,
        spec: k2.spec(1),
        shared: (k2.native.alpha, k2.native.beta),
        preprocessed_commitment: &common.preprocessed.as_ref().unwrap().commitment,
        query_paths: &paths,
    };
    let (public, private) = LeafCircuit::pack_unchecked(&witness);
    let e = leaf
        .run_packed(&public, &private, &paths)
        .expect_err("a wrong-shape proof packed past the check");
    eprintln!("  packed anyway: {e}");

    // K = 5's shard 0 (with T_input) into the middle-shard leaf.
    let (proof0, common0) = k5.shard(0);
    let paths0 = k5.paths(0);
    let e = run_shard(&k5, &leaf, 0, &proof0, &common0, &paths0, |_, _| {}).unwrap_err();
    assert!(
        matches!(e, LeafRunError::Shape(ShapeError::WithInput { .. })),
        "{e}"
    );
    let e = run_shard(&k5, &leaf, 0, &proof0, &common0, &paths0, |s, _| {
        s.with_input = false
    })
    .unwrap_err();
    assert!(
        matches!(e, LeafRunError::Shape(ShapeError::InstanceCount { .. })),
        "{e}"
    );

    // A second cap root (cap height 1) on the main commitment, both as a reference and as an
    // input: refused like lrup's `check_cap_sizes`.
    let (mut proof, common) = k5.shard(i);
    let mut roots = proof.commitments.main.roots().to_vec();
    roots.push(roots[0]);
    proof.commitments.main = lrup_backend_p3::Cap::new(roots);
    let paths = k5.paths(i);
    let e = run_shard(&k5, &leaf, i, &proof, &common, &paths, |_, _| {}).unwrap_err();
    assert!(
        matches!(
            e,
            LeafRunError::Shape(ShapeError::CapRoots {
                commitment: "main",
                roots: 2
            })
        ),
        "{e}"
    );
    assert!(matches!(
        LeafShape::from_reference(proof, false),
        Err(ShapeError::CapRoots { .. })
    ));

    // T_range at other than 2^RANGE_BITS rows is not a shape.
    let (mut proof, _) = k5.shard(i);
    *proof.degree_bits.last_mut().unwrap() = lrup_air::range::RANGE_BITS - 1;
    assert!(matches!(
        LeafShape::from_reference(proof, false),
        Err(ShapeError::DegreeBits(_))
    ));
}

/// Negatives on a middle shard of K = 5, each rejected at execution (the proof tampers are
/// rejected natively too).
#[test]
fn tampered_shards_are_rejected() {
    let fx = Fixture::load(Hole7::K5);
    let i = 2;
    let st = &fx.statements[i];
    let leaf = LeafCircuit::build(&inner(), &fx.shape(i)).unwrap();
    let paths = fx.paths(i);
    let (honest, common) = fx.shard(i);
    run_shard(&fx, &leaf, i, &honest, &common, &paths, |_, _| {}).expect("the honest shard");

    let reject = |what: &str, r: Result<Traces<EF>, LeafRunError>| match r {
        Err(LeafRunError::Run(e)) => eprintln!("{what}: rejected at execution: {e}"),
        Err(e) => panic!("{what}: refused before execution, not by the circuit: {e}"),
        Ok(_) => panic!("{what}: accepted"),
    };

    // Inputs that are not proof data.
    type Change = fn(&mut ShardSpec, &mut (EF, EF));
    let changes: [(&str, Change); 6] = [
        ("wrong alpha", |_, s| s.0 += EF::ONE),
        ("wrong beta", |_, s| s.1 += EF::ONE),
        ("wrong id_start", |sp, _| sp.id_start += 1),
        ("wrong id_end", |sp, _| sp.id_end -= 1),
        ("wrong is_final", |sp, _| sp.is_final = !sp.is_final),
        ("alpha and beta swapped", |_, s| *s = (s.1, s.0)),
    ];
    for (what, change) in changes {
        reject(
            what,
            run_shard(&fx, &leaf, i, &honest, &common, &paths, change),
        );
    }

    // A wrong preprocessed commitment (a middle shard's is T_range's constant).
    let mut wrong = common.preprocessed.as_ref().unwrap().commitment.clone();
    let mut roots = wrong.roots().to_vec();
    roots[0][0] += F::ONE;
    wrong = lrup_backend_p3::Cap::new(roots);
    reject(
        "wrong preprocessed commitment",
        leaf.run(&LeafWitness {
            proof: &honest,
            spec: fx.spec(i),
            shared: (fx.native.alpha, fx.native.beta),
            preprocessed_commitment: &wrong,
            query_paths: &paths,
        }),
    );

    // Proof tampers.
    let native_rejects = |proof: &BatchProof<D3Config>| {
        verify_batch_shared(
            &inner(),
            &st.airs,
            proof,
            &st.public_values,
            &common,
            &fx.shared(),
        )
        .is_err()
    };
    type Tamper = fn(&mut BatchProof<D3Config>);
    let tampers: [(&str, Tamper); 5] = [
        ("modified terminal", |p| {
            p.lookup_terminals.iter_mut().flatten().next().unwrap().0 += EF::ONE;
        }),
        ("modified opened value (trace)", |p| {
            p.opened_values.instances[0].base_opened_values.trace_local[0] += EF::ONE;
        }),
        ("modified opened value (permutation)", |p| {
            p.opened_values.instances[1].permutation_next[0] += EF::ONE;
        }),
        ("modified opened value (quotient)", |p| {
            p.opened_values.instances[3]
                .base_opened_values
                .quotient_chunks[0][0] += EF::ONE;
        }),
        ("bad query PoW witness", |p| {
            p.opening_proof.query_pow_witness += F::ONE;
        }),
    ];
    for (what, tamper) in tampers {
        let (mut proof, _) = fx.shard(i);
        tamper(&mut proof);
        assert!(native_rejects(&proof), "native accepts a {what}");
        reject(
            what,
            run_shard(&fx, &leaf, i, &proof, &common, &paths, |_, _| {}),
        );
    }

    // Merkle paths: a sibling of an input opening and of a commit-phase opening.
    for (input, place) in [(true, "input batch"), (false, "commit phase")] {
        let mut tampered = paths.clone();
        let chain = if input {
            &mut tampered[0].input[0]
        } else {
            &mut tampered[0].commit_phase[0]
        };
        chain[0][0] += F::ONE;
        reject(
            &format!("modified Merkle sibling ({place})"),
            run_shard(&fx, &leaf, i, &honest, &common, &tampered, |_, _| {}),
        );
    }
}

/// The leaf checks the query proof of work at lrup's full 22 bits, and the commit and
/// batch phases at 0 bits, as natively.
///
/// The in-circuit check is `p3-recursion`'s `check_pow_witness`, called by the FRI verifier with
/// the verifier parameters' `query_pow_bits` (`pcs/fri/targets.rs`, `get_challenges_circuit`).
/// A full-leaf test cannot isolate it: the witness also moves the query indices, which breaks the
/// proof's openings. So the gadget is tested on a native transcript state: a witness whose first
/// 21 sampled bits are zero but whose 22nd is one passes at 21 bits and fails at 22.
#[test]
fn query_pow_is_checked_at_full_bits() {
    let params = inner();
    let p = params.pcs_verifier_params();
    assert_eq!(p.query_pow_bits(), 22);
    assert_eq!(p.commit_pow_bits(), 0);
    assert_eq!(FriParams::LRUP_INNER.query_pow_bits, 22);
    assert_eq!(FriParams::LRUP_INNER.batch_pow_bits, 0);
    assert_eq!(FriParams::LRUP_INNER.commit_pow_bits, 0);

    let observed: Vec<F> = (1..=7u64).map(|v| F::from_u64(v * 0x1234_5677)).collect();
    let mut native = params.initialise_challenger();
    for &v in &observed {
        native.observe(v);
    }
    let bits = 22;
    let honest = native.clone().grind(bits);
    let short = grind_exactly(&native, bits);
    let sampled = |w: F| {
        let mut c = native.clone();
        c.observe(w);
        c.sample_bits(bits)
    };
    assert_eq!(sampled(honest), 0);
    assert_eq!(sampled(short), 1 << (bits - 1));

    for (witness, check_bits, ok) in [
        (honest, 22, true),
        (short, 22, false),
        (short, 21, true),
        (honest + F::ONE, 22, false),
    ] {
        let mut builder = CircuitBuilder::<EF>::new();
        params
            .prepare_circuit_for_verification(&mut builder)
            .unwrap();
        let mut ch = CircuitChallenger::<12, 6, Poseidon2Config>::new(PERM);
        let inputs: Vec<_> = observed.iter().map(|_| builder.public_input()).collect();
        let w = builder.public_input();
        for &t in &inputs {
            RecursiveChallenger::<F, EF>::observe(&mut ch, &mut builder, t);
        }
        RecursiveChallenger::<F, EF>::check_pow_witness(&mut ch, &mut builder, check_bits, w)
            .unwrap();
        let circuit = builder.build().unwrap();
        let mut runner = circuit.runner();
        let mut public: Vec<EF> = observed.iter().map(|&v| EF::from(v)).collect();
        public.push(EF::from(witness));
        runner.set_public_inputs(&public).unwrap();
        assert_eq!(
            runner.run().is_ok(),
            ok,
            "witness {witness} checked at {check_bits} bits"
        );
    }
}

/// A witness whose first `bits - 1` sampled bits are zero and whose last is one.
fn grind_exactly(state: &Challenger, bits: usize) -> F {
    let target = 1usize << (bits - 1);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(16)) as u64;
    let found = AtomicBool::new(false);
    let next = AtomicU64::new(0);
    let result = Mutex::new(None);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                while !found.load(Ordering::Relaxed) {
                    let start = next.fetch_add(4096, Ordering::Relaxed);
                    for k in start..start + 4096 {
                        let w = F::from_u64(k);
                        let mut c = state.clone();
                        c.observe(w);
                        if c.sample_bits(bits) == target {
                            found.store(true, Ordering::Relaxed);
                            let mut r = result.lock().unwrap();
                            if r.is_none() {
                                *r = Some(w);
                            }
                            return;
                        }
                    }
                }
            });
        }
    });
    result.into_inner().unwrap().expect("a witness exists")
}

/// The id checks (lrup's `check_id_end`) and `is_final`'s booleanity, on their own.
#[test]
fn id_range_and_flag_checks() {
    let max = (1u64 << MAX_ID_BITS) - 1;
    let p = F::ORDER_U64;
    let cases: [(u64, u64, bool); 8] = [
        (205, 4742, true),
        (7, 7, true),
        (0, max, true),
        (max, max, true),
        (8, 7, false),
        (205, max + 1, false),
        (max + 1, max + 1, false),
        // id_start "negative": id_end - id_start would be small without the id_start check.
        (p - 1, 3, false),
    ];
    for (id_start, id_end, ok) in cases {
        let mut builder = CircuitBuilder::<EF>::new();
        inner()
            .prepare_circuit_for_verification(&mut builder)
            .unwrap();
        let s = builder.public_input();
        let e = builder.public_input();
        assert_id_range(&mut builder, s, e).unwrap();
        let circuit = builder.build().unwrap();
        let mut runner = circuit.runner();
        runner
            .set_public_inputs(&[EF::from_u64(id_start), EF::from_u64(id_end)])
            .unwrap();
        assert_eq!(runner.run().is_ok(), ok, "ids ({id_start}, {id_end})");
    }
    // An id that is not a base-field element.
    let mut builder = CircuitBuilder::<EF>::new();
    inner()
        .prepare_circuit_for_verification(&mut builder)
        .unwrap();
    let s = builder.public_input();
    let e = builder.public_input();
    assert_id_range(&mut builder, s, e).unwrap();
    let circuit = builder.build().unwrap();
    let mut runner = circuit.runner();
    let ext = EF::from_basis_coefficients_slice(&[F::from_u64(9), F::ONE, F::ZERO]).unwrap();
    runner.set_public_inputs(&[EF::from_u64(5), ext]).unwrap();
    assert!(runner.run().is_err(), "an extension-valued id_end");

    // lrup's bound: 2^29 - 1 is a valid id_end, 2^29 is not.
    assert!(lrup_backend_p3::shard_specs(1, &[max as u32]).is_ok());
    assert!(lrup_backend_p3::shard_specs(1, &[(max + 1) as u32]).is_err());

    // `assert_bool` is a BoolCheck ALU row: execution copies the value, the ALU AIR enforces
    // `b (b - 1) = 0`, so a non-boolean `is_final` is rejected at proving (the layer proof does
    // not verify), not at execution.
    for (flag, ok) in [(0u64, true), (1, true), (2, false)] {
        let mut builder = CircuitBuilder::<EF>::new();
        inner()
            .prepare_circuit_for_verification(&mut builder)
            .unwrap();
        let b = builder.public_input();
        builder.assert_bool(b);
        let _ = builder.mul(b, b);
        let circuit = builder.build().unwrap();
        let mut runner = circuit.runner();
        runner.set_public_inputs(&[EF::from_u64(flag)]).unwrap();
        let traces = runner.run().expect("execution does not check booleanity");
        let layer = D3Config::recursion_layer(FriParams::TEST).unwrap();
        let proved = prove_layer(&layer, &circuit, &traces);
        if let Err(e) = &proved {
            eprintln!("is_final = {flag}: {e}");
        }
        assert_eq!(proved.is_ok(), ok, "is_final = {flag}");
    }
}

/// The aliasing hazard: `connect`-ing a public input to a constant (or to another public
/// input) executes, but both rows create the same witness on the witness bus, so the layer proof
/// fails native verification with `TerminalSumNonZero`. Pinning through an ALU difference proves.
/// `check_single_source` flags exactly the failing circuits, and every leaf passes it (checked in
/// `LeafCircuit::build`).
#[test]
fn public_input_aliasing_hazard() {
    for (mode, aliased) in [
        ("connect to const", true),
        ("ALU difference", false),
        ("connect two publics", true),
    ] {
        let mut builder = CircuitBuilder::<EF>::new();
        inner()
            .prepare_circuit_for_verification(&mut builder)
            .unwrap();
        let x = builder.public_input();
        let y = builder.public_input();
        let product = builder.mul(x, y);
        let _ = builder.add(product, x);
        let five = builder.define_const(EF::from_u32(5));
        match mode {
            "connect to const" => builder.connect(x, five),
            "ALU difference" => {
                let d = builder.sub(x, five);
                builder.assert_zero(d);
            }
            _ => builder.connect(x, y),
        }
        let circuit = builder.build().unwrap();
        assert_eq!(check_single_source(&circuit).is_err(), aliased, "{mode}");
        let mut runner = circuit.runner();
        let y_value = if mode == "connect two publics" { 5 } else { 7 };
        runner
            .set_public_inputs(&[EF::from_u32(5), EF::from_u32(y_value)])
            .unwrap();
        let traces = runner
            .run()
            .expect("execution does not notice the aliasing");
        let layer = D3Config::recursion_layer(FriParams::TEST).unwrap();
        match prove_layer(&layer, &circuit, &traces) {
            Ok(_) => assert!(!aliased, "{mode}: the aliased circuit proved and verified"),
            Err(e) => {
                assert!(aliased, "{mode}: {e}");
                assert!(e.contains("TerminalSumNonZero"), "{mode}: {e}");
            }
        }
    }
}

fn reset_peak_rss() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn peak_rss_mib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            let line = s.lines().find(|l| l.starts_with("VmHWM:"))?.to_owned();
            line.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .map_or(0, |kib| kib / 1024)
}

fn permutations(traces: &Traces<EF>) -> [usize; 2] {
    [PERM.for_challenger(), PERM].map(|config| {
        traces
            .non_primitive_trace::<Poseidon2Trace<F>>(&NpoTypeId::poseidon2_perm(config))
            .map_or(0, |t| t.operations.len())
    })
}

/// Both K = 5 leaf variants (shard 2: middle/final; shard 0: with T_input) proved under
/// `FriParams::recursion_from_env()` and verified natively against their expected Statements; a
/// changed or forged Statement is rejected.
#[test]
#[ignore = "proves leaf circuits; run explicitly on one thread"]
fn prove_one_leaf() {
    eprintln!(
        "threads: {} (feature parallel: {})",
        std::thread::available_parallelism().map_or(0, |n| n.get()),
        cfg!(feature = "parallel")
    );
    let fx = Fixture::load(Hole7::K5);
    for i in [2, 0] {
        prove_leaf(&fx, i);
    }
}

fn prove_leaf(fx: &Fixture, i: usize) {
    let (proof, common) = fx.shard(i);
    eprintln!("== K5 shard {i}: inner degree bits {:?}", proof.degree_bits);
    let expected = fx.expected(i, &common).to_statement();
    let paths = fx.paths(i);
    let shape = fx.shape(i);

    reset_peak_rss();
    let start = Instant::now();
    let leaf = LeafCircuit::build(&inner(), &shape).unwrap();
    eprintln!(
        "== circuit build {:.2?}, peak RSS {} MiB; public inputs {}, private inputs {}",
        start.elapsed(),
        peak_rss_mib(),
        leaf.circuit.public_flat_len,
        leaf.circuit.private_flat_len
    );

    reset_peak_rss();
    let start = Instant::now();
    let traces = run_shard(fx, &leaf, i, &proof, &common, &paths, |_, _| {}).unwrap();
    let run = start.elapsed();
    assert_eq!(statement_values(&traces).unwrap(), expected);
    let [challenger_perms, mmcs_perms] = permutations(&traces);
    let recompose_rows: usize = traces
        .non_primitive_traces
        .iter()
        .filter(|(id, _)| format!("{id:?}").to_lowercase().contains("recompose"))
        .map(|(_, t)| t.rows())
        .sum();
    eprintln!("== execution {run:.2?}, peak RSS {} MiB", peak_rss_mib());
    eprintln!(
        "   ops: witness {}, const {}, public {}, ALU {}, recompose rows {recompose_rows}",
        traces.witness_trace.num_rows(),
        traces.const_trace.values.len(),
        traces.public_trace.values.len(),
        traces.alu_trace.op_kind.len()
    );
    eprintln!(
        "   Poseidon2 permutations: challenger {challenger_perms}, MMCS/ordinary {mmcs_perms}"
    );

    reset_peak_rss();
    let params = FriParams::recursion_from_env();
    let layer_config = D3Config::recursion_layer(params).unwrap();
    let mut layer = prove_layer_with_statement(&layer_config, &leaf.circuit, &traces, &expected)
        .expect("the leaf proves and verifies against its Statement");
    let prove_rss = peak_rss_mib();
    eprintln!("== layer proof ({params:?}, table packing {TABLE_PACKING:?})");
    eprintln!(
        "   prepare {:.2?}, prove {:.2?}, native verify {:.2?}, peak RSS {prove_rss} MiB",
        layer.prepare, layer.prove, layer.verify
    );
    let rows: Vec<usize> = layer.proof.rows.iter().collect();
    eprintln!("   primitive table rows (Const, Public, ALU): {rows:?}");
    for entry in &layer.proof.non_primitives {
        eprintln!(
            "   non-primitive {}: {} rows, {} lanes",
            entry.op_type, entry.rows, entry.lanes
        );
    }
    eprintln!(
        "   committed degree bits per table: {:?}",
        layer.proof.proof.degree_bits
    );

    // The verifier checks the Statement: any changed output is rejected.
    for slot in [0, 7, 12, 16, 17, 18, 24] {
        let mut wrong = expected.clone();
        wrong[slot] += F::ONE;
        let e = layer
            .verifier
            .verify(&layer.proof, &wrong)
            .expect_err("a changed Statement");
        eprintln!("   changed Statement slot {slot}: {e:?}");
    }
    // ... and is bound by the proof: changing the values the proof carries, and expecting the
    // changed values, is rejected too.
    let statement = NpoTypeId::statement();
    for slot in [0, 7, 12, 16, 17, 18, 24] {
        let entry = layer
            .proof
            .non_primitives
            .iter_mut()
            .find(|e| e.op_type == statement)
            .expect("the Statement table");
        entry.public_values[slot] += F::ONE;
        let forged = entry.public_values.clone();
        let e = layer
            .verifier
            .verify(&layer.proof, &forged)
            .expect_err("a forged Statement");
        eprintln!("   forged Statement slot {slot}: {e:?}");
        let entry = layer
            .proof
            .non_primitives
            .iter_mut()
            .find(|e| e.op_type == statement)
            .unwrap();
        entry.public_values[slot] -= F::ONE;
    }
    layer
        .verifier
        .verify(&layer.proof, &expected)
        .expect("the restored proof verifies");
    eprintln!(
        "   layer batch proof: {} bytes serialized",
        serialized_size(layer.proof.proof)
    );
}

/// Serialized size of a layer's batch proof: lrup's monolithic certificate encoding (bincode
/// 1, fixed-width) of the same `BatchProof` type, minus its 4-byte `id_end`.
fn serialized_size(proof: BatchProof<D3Config>) -> usize {
    let BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    } = proof;
    let cert = lrup_backend_p3::Certificate {
        batch_proof: BatchProof {
            commitments,
            opened_values,
            opening_proof,
            lookup_terminals,
            degree_bits,
            lookup_pow_witness,
            ood_pow_witness,
        },
        id_end: 0,
    };
    cert.to_bytes().len() - 4
}
