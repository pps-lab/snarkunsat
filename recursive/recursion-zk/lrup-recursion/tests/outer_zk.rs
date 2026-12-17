//! The outer hiding wrap (`lrup_recursion::outer_zk`) over the aggregation roots of the
//! K = 2 and K = 5 fixtures, at the production parameters (`OuterZkConfig::PRODUCTION`, 3/143/22,
//! 140.70 bits).
//!
//! - `outer_config_parameters` (fast): the parameters, the hiding budget and the padded packing.
//! - `k2_wrap_states_exactly_the_root_values`: the wrap proof verifies natively against the wrap
//!   key with exactly (formula commitment, K), the commitment being the native mirror's salted
//!   hash of the root's (formula root, n) under the returned opening; any changed value, and the
//!   root's own 8 values, are rejected; every table is padded to the hiding budget and doubled;
//!   the proof lies within the ledger's outer-wrap bound.
//!
//! These wraps are of public-formula roots (the fixtures): the wrap circuit is a function of the
//! root key alone, so they exercise it fully. The private-formula `--zk` pipeline end to end is
//! `tests/private_formula.rs` (and `tests/pipeline.rs`).
//! - `k2_wraps_share_nothing`: two wraps of one root proof from one preparation, and a third from
//!   an independent preparation (fresh OS seeds), share no commitment root, Merkle digest, salt,
//!   out-of-domain value, random-codeword or FRI value, query row or LogUp terminal; each proof's
//!   terminals sum to zero; the three share one verifying key.
//! - `wrap_shape_is_witness_independent`: a second K = 2 certificate of hole7 (another cut, so
//!   other `id_end`s, binding digests, `(alpha, beta)` and shard proofs) with the same shard shapes
//!   gives the same root key and the same wrap key; its wrap proof has the shape of the first and
//!   verifies under the first tree's wrap key.
//! - `k5_wrap_verifies`: K = 5, and the keys of different K differ and refuse each other's proofs.
//! - `tampered_root_is_rejected`: a root statement claiming other values, a root proof with a
//!   changed opening, a proof of another circuit (a K = 5 node, the K = 2 root) are refused natively
//!   and, packed anyway, rejected at execution; a non-root key does not build a wrap.
//! - `wrap_key_is_recomputable`: building the key twice from the root key gives the same key.
//!
//! Hiding proofs at these parameters take minutes and several GB each and run on one thread:
//! they are serialized by a lock, whatever `--test-threads`.
//!
//! ```sh
//! cargo test --locked --release --test outer_zk -- --test-threads=1
//! cargo test --locked --release --test outer_zk -- --ignored --nocapture --test-threads=1
//! ```

use std::collections::{BTreeSet, HashMap};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

use lrup_backend_p3::{ShardSpec, ShardedCertificate, ShardedVerification, verify_sharded_parts};
use lrup_recursion::config::{D3Config, DIGEST, EF, F, FriParams, inner_common, inner_proof};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::formula::{Salt, ZkStatement, fresh_salt};
use lrup_recursion::leaf::{LeafCircuit, LeafOutputs, LeafShape, LeafWitness};
use lrup_recursion::ledger::{Fri, ProofShape, ShapeBound, TARGET_BITS};
use lrup_recursion::mono::prove_layer_with_statement;
use lrup_recursion::node::{
    ChildKey, NodeCircuit, NodeError, NodeRole, ProvedSubtree, RootOutputs, Subtree,
};
use lrup_recursion::outer_zk::{
    OuterZkConfig, ProvedWrap, WrapCircuit, WrapError, WrapProof, WrapProver, WrapVerifier,
};
use lrup_recursion::shard::shard_query_paths;
use lrup_recursion::statement::{ShardStatement, shard_statements, statement_bus_layout};
use lrup_recursion::tree::Tree;
use p3_batch_stark::{BatchProof, BusLayout, CommonData, SharedLookupChallenges};
use p3_circuit_prover::config::GOLDILOCKS_D3_W12_ZK_SALT_ELEMS;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_uni_stark::StarkOpeningLayout;

// ---------------------------------------------------------------------------------------------
// Trees

/// One sharded certificate of hole7, verified natively.
struct Fixture {
    bytes: Vec<u8>,
    statements: Vec<ShardStatement>,
    layout: BusLayout,
    native: ShardedVerification,
    num_clauses: usize,
}

impl Fixture {
    fn from_bytes(bytes: Vec<u8>) -> Self {
        let cert = ShardedCertificate::from_bytes(&bytes).unwrap();
        let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
        let input_id_start = input.id_start as usize - input.clauses.len();
        let native = verify_sharded_parts(&input.clauses, input_id_start, &cert).unwrap();
        let statements = shard_statements(&input, &cert).unwrap();
        let layout = statement_bus_layout(&input).unwrap();
        Self {
            bytes,
            statements,
            layout,
            native,
            num_clauses: input.clauses.len(),
        }
    }

    fn num_shards(&self) -> usize {
        self.statements.len()
    }

    fn spec(&self, i: usize) -> ShardSpec {
        self.native.shards[i].spec
    }

    fn shard(&self, i: usize) -> (BatchProof<D3Config>, CommonData<D3Config>) {
        let mut cert = ShardedCertificate::from_bytes(&self.bytes).unwrap();
        let proof = cert.shards.swap_remove(i).batch_proof;
        let common = inner_common(self.statements[i].common(&proof.degree_bits));
        (inner_proof(proof), common)
    }

    fn shape(&self, i: usize) -> LeafShape {
        LeafShape::from_reference(self.shard(i).0, self.spec(i).with_input).unwrap()
    }

    fn expected(&self, i: usize) -> LeafOutputs {
        let (_, common) = self.shard(i);
        let native = &self.native.shards[i];
        let spec = native.spec;
        LeafOutputs {
            binding_digest: native.binding_digest,
            alpha: self.native.alpha,
            beta: self.native.beta,
            terminal_sum: native.terminal_sum,
            id_start: spec.id_start,
            id_end: spec.id_end,
            is_final: spec.is_final,
            with_input: spec.with_input,
            preprocessed_root: common.preprocessed.as_ref().unwrap().commitment.roots()[0],
        }
    }

    fn root_outputs(&self) -> RootOutputs {
        RootOutputs {
            formula_root: self.expected(0).preprocessed_root,
            n: u32::try_from(self.num_clauses).unwrap(),
            num_shards: u32::try_from(self.num_shards()).unwrap(),
        }
    }
}

/// A proved aggregation tree: the root circuit, its key and proof, and every proved node.
struct ProvedTree {
    fx: Fixture,
    shapes: Vec<LeafShape>,
    root: NodeCircuit,
    root_key: ChildKey,
    root_proof: Subtree,
    /// By subtree `(start, len)`, every proved inner node.
    nodes: HashMap<(usize, usize), Subtree>,
    /// The root's children's keys and proofs.
    root_children: Vec<ChildKey>,
    root_inputs: Vec<Subtree>,
}

fn layer_config() -> D3Config {
    D3Config::recursion_layer(FriParams::recursion_from_env()).unwrap()
}

fn prove(circuit: &lrup_recursion::node::NodeCircuit, inputs: &[&Subtree]) -> ProvedSubtree {
    circuit
        .prove(&layer_config(), inputs)
        .unwrap_or_else(|e| panic!("{}: {e}", circuit.label()))
}

/// Prove every leaf, node and the root of `fx`'s certificate (as `tests/aggregation.rs` does,
/// without measurements).
fn prove_tree(fx: Fixture) -> ProvedTree {
    let inner = D3Config::lrup_inner();
    let k = fx.num_shards();
    let mut circuits: Vec<LeafCircuit> = Vec::new();
    let mut variant_keys: Vec<ChildKey> = Vec::new();
    let mut leaves = Vec::with_capacity(k);
    let mut leaf_keys = Vec::with_capacity(k);
    let mut shapes = Vec::with_capacity(k);
    for i in 0..k {
        let shape = fx.shape(i);
        let at = match circuits.iter().position(|c| *c.shape() == shape) {
            Some(at) => at,
            None => {
                circuits.push(LeafCircuit::build(&inner, &shape).unwrap());
                circuits.len() - 1
            }
        };
        let (proof, common) = fx.shard(i);
        let st = &fx.statements[i];
        let shared = SharedLookupChallenges {
            alpha: fx.native.alpha,
            beta: fx.native.beta,
            layout: fx.layout.clone(),
        };
        let paths = shard_query_paths(
            &inner,
            &st.airs,
            &st.public_values,
            &proof,
            &common,
            &shared,
        )
        .unwrap();
        let traces = circuits[at]
            .run(&LeafWitness {
                proof: &proof,
                spec: fx.spec(i),
                shared: (fx.native.alpha, fx.native.beta),
                preprocessed_commitment: &common.preprocessed.as_ref().unwrap().commitment,
                query_paths: &paths,
            })
            .unwrap();
        let statement = fx.expected(i).to_statement();
        let layer =
            prove_layer_with_statement(&layer_config(), &circuits[at].circuit, &traces, &statement)
                .unwrap();
        let proved = ProvedSubtree::new(layer, statement);
        if at == variant_keys.len() {
            variant_keys.push(ChildKey::leaf(
                &shape,
                proved.verifier.clone(),
                Arc::clone(&proved.subtree.proof),
                proved.subtree.statement.clone(),
            ));
        }
        leaf_keys.push(variant_keys[at].clone());
        leaves.push(proved.subtree);
        shapes.push(shape);
    }
    drop(circuits);

    let tree = Tree::rfc6962(k).unwrap();
    let variant = |i: usize| usize::from(i != 0);
    let mut node_circuits: HashMap<String, (NodeCircuit, ChildKey)> = HashMap::new();
    let mut nodes = HashMap::new();
    let mut root = None;
    tree.fold(
        &mut |i| (leaves[i].clone(), leaf_keys[i].clone()),
        &mut |t, (l, lk), (r, rk)| {
            let kind = t.kind(&variant);
            if t.len() == k {
                let circuit = NodeCircuit::build(&[&lk, &rk], NodeRole::Root).unwrap();
                let p = prove(&circuit, &[&l, &r]);
                let key = circuit.key(&p);
                let subtree = p.subtree.clone();
                root = Some((circuit, key, p.subtree, vec![lk.clone(), rk], vec![l, r]));
                return (subtree, lk);
            }
            if !node_circuits.contains_key(&kind) {
                let circuit = NodeCircuit::build(&[&lk, &rk], NodeRole::Inner).unwrap();
                let p = prove(&circuit, &[&l, &r]);
                let key = circuit.key(&p);
                node_circuits.insert(kind.clone(), (circuit, key));
                nodes.insert((t.start(), t.len()), p.subtree.clone());
                return (p.subtree, node_circuits[&kind].1.clone());
            }
            let (circuit, key) = &node_circuits[&kind];
            let p = prove(circuit, &[&l, &r]);
            nodes.insert((t.start(), t.len()), p.subtree.clone());
            (p.subtree, key.clone())
        },
    );
    let (root, root_key, root_proof, root_children, root_inputs) = root.unwrap_or_else(|| {
        let circuit = NodeCircuit::build(&[&leaf_keys[0]], NodeRole::Root).unwrap();
        let p = prove(&circuit, &[&leaves[0]]);
        let key = circuit.key(&p);
        (
            circuit,
            key,
            p.subtree,
            vec![leaf_keys[0].clone()],
            vec![leaves[0].clone()],
        )
    });
    assert!(root_key.is_root());
    assert_eq!(root_proof.statement, fx.root_outputs().to_statement());
    ProvedTree {
        fx,
        shapes,
        root,
        root_key,
        root_proof,
        nodes,
        root_children,
        root_inputs,
    }
}

fn k2() -> &'static ProvedTree {
    static TREE: OnceLock<ProvedTree> = OnceLock::new();
    TREE.get_or_init(|| {
        prove_tree(Fixture::from_bytes(
            std::fs::read(Hole7::K2.path()).unwrap(),
        ))
    })
}

fn k5() -> &'static ProvedTree {
    static TREE: OnceLock<ProvedTree> = OnceLock::new();
    TREE.get_or_init(|| {
        prove_tree(Fixture::from_bytes(
            std::fs::read(Hole7::K5.path()).unwrap(),
        ))
    })
}

/// A second K = 2 certificate of hole7: lrup's sharded prover with the first shard cut a few
/// lines before the fixture's, chosen so that every shard keeps the fixture's shape.
fn k2_other_cut() -> &'static ProvedTree {
    static TREE: OnceLock<ProvedTree> = OnceLock::new();
    TREE.get_or_init(|| {
        let reference = k2();
        let lrup =
            std::fs::read_to_string(lrup_recursion::fixtures::dir().join("hole7.lrup")).unwrap();
        let proof = lrup_core::parse_lrup(&lrup);
        let terminal = proof.lrup_lines.last().unwrap().id;
        let cut = reference.fx.spec(0).id_end;
        for delta in 1..=8 {
            let (cert, _) = lrup_backend_p3::prove_sharded(&proof, &[cut - delta, terminal]);
            let fx = Fixture::from_bytes(cert.to_bytes());
            let shapes: Vec<LeafShape> = (0..fx.num_shards()).map(|i| fx.shape(i)).collect();
            if shapes == reference.shapes {
                eprintln!("second K = 2 certificate: shard 0 ends at {}", cut - delta);
                return prove_tree(fx);
            }
        }
        panic!("no nearby cut keeps the fixture's shard shapes");
    })
}

// ---------------------------------------------------------------------------------------------
// Hiding proofs

/// Hiding proofs take minutes and several GB each: one at a time.
fn hiding_lock() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    LOCK.lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// The K = 2 wrap prover (production parameters) and its first proof.
struct Wrapped {
    prover: WrapProver,
    proof: ProvedWrap,
}

fn wrap(tree: &ProvedTree) -> Wrapped {
    let _guard = hiding_lock();
    let prover = WrapProver::new(&tree.root_key, &OuterZkConfig::PRODUCTION).unwrap();
    let proof = prover.prove(&tree.root_proof).unwrap();
    eprintln!(
        "K = {} wrap: prepare {:.2?}, run {:.2?}, prove {:.2?}, verify {:.2?}, degree bits {:?}",
        tree.fx.num_shards(),
        prover.prepare,
        proof.run,
        proof.prove,
        proof.verify,
        proof.proof.proof.degree_bits
    );
    Wrapped { prover, proof }
}

fn k2_wrapped() -> &'static Wrapped {
    static WRAPPED: OnceLock<Wrapped> = OnceLock::new();
    WRAPPED.get_or_init(|| wrap(k2()))
}

fn k5_wrapped() -> &'static Wrapped {
    static WRAPPED: OnceLock<Wrapped> = OnceLock::new();
    WRAPPED.get_or_init(|| wrap(k5()))
}

/// The hiding-aware shape of a wrap proof as the ledger counts it.
fn wrap_shape(proof: &WrapProof) -> ProofShape {
    ProofShape::of_wrap(proof, OuterZkConfig::PRODUCTION.params().log_blowup)
}

/// Every value a wrap proof discloses that depends on the witness or the prover's randomness
/// (as the fork's `goldilocks_d3_zk` walk): excluded are the public key (preprocessed commitment
/// and the preprocessed round's openings), the statement, the shape metadata and the
/// proof-of-work nonces.
#[derive(Default)]
struct Disclosed {
    /// Commitment roots (main, permutation, quotient, randomization, FRI layers) and Merkle
    /// sibling digests.
    digests: Vec<[u64; DIGEST]>,
    salts: Vec<Vec<u64>>,
    /// Out-of-domain values, random-codeword openings, FRI sibling values, the final polynomial.
    ext_values: Vec<[u64; 3]>,
    /// The LogUp terminals.
    terminals: Vec<[u64; 3]>,
    /// Query rows of the private rounds.
    base_values: Vec<u64>,
    /// Field elements of the whole proof, public parts included (size estimate).
    elements: usize,
}

fn base(x: F) -> u64 {
    x.as_canonical_u64()
}

fn ext(x: EF) -> [u64; 3] {
    let c: &[F] = x.as_basis_coefficients_slice();
    [base(c[0]), base(c[1]), base(c[2])]
}

fn disclosed(proof: &WrapProof) -> Disclosed {
    let mut out = Disclosed::default();
    let batch = &proof.proof;
    let layout = StarkOpeningLayout::new(true);
    let preprocessed_round = proof
        .stark_common
        .preprocessed
        .is_some()
        .then_some(layout.preprocessed);

    let commitments = &batch.commitments;
    let mut roots = vec![&commitments.main, &commitments.quotient_chunks];
    roots.extend(commitments.permutation.as_ref());
    roots.extend(commitments.random.as_ref());
    let (random_openings, fri) = &batch.opening_proof;
    roots.extend(fri.commit_phase_commits.iter());
    for cap in roots {
        out.digests.extend(cap.roots().iter().map(|d| d.map(base)));
    }
    for instance in &batch.opened_values.instances {
        let values = &instance.base_opened_values;
        let mut ood: Vec<EF> = values.trace_local.clone();
        ood.extend(values.trace_next.iter().flatten());
        ood.extend(values.quotient_chunks.iter().flatten());
        ood.extend(values.random.iter().flatten());
        ood.extend(&instance.permutation_local);
        ood.extend(&instance.permutation_next);
        out.ext_values.extend(ood.into_iter().map(ext));
        out.elements += 3
            * (values.preprocessed_local().map_or(0, <[_]>::len)
                + values.preprocessed_next().map_or(0, <[_]>::len));
    }
    for (round, matrices) in random_openings.iter().enumerate() {
        for values in matrices.iter().flatten() {
            if Some(round) == preprocessed_round {
                assert!(
                    values.is_empty(),
                    "public preprocessing has no random codewords"
                );
            }
            out.ext_values.extend(values.iter().copied().map(ext));
        }
    }
    out.terminals
        .extend(batch.lookup_terminals.iter().flatten().map(|t| ext(t.0)));
    for (round, opening) in fri.input_openings.iter().enumerate() {
        let (salts, pruned) = &opening.opening_proof;
        if Some(round) == preprocessed_round {
            out.elements += opening
                .opened_values
                .iter()
                .flatten()
                .map(Vec::len)
                .sum::<usize>()
                + salts.iter().flatten().map(Vec::len).sum::<usize>()
                + DIGEST * pruned.sibling_hashes.len();
            continue;
        }
        for row in opening.opened_values.iter().flatten() {
            out.base_values.extend(row.iter().copied().map(base));
        }
        for salt in salts.iter().flatten() {
            assert_eq!(salt.len(), GOLDILOCKS_D3_W12_ZK_SALT_ELEMS);
            out.salts.push(salt.iter().copied().map(base).collect());
        }
        out.digests
            .extend(pruned.sibling_hashes.iter().map(|d| d.map(base)));
    }
    for step in &fri.commit_phase_openings {
        for values in &step.sibling_values {
            out.ext_values.extend(values.iter().copied().map(ext));
        }
        let (salts, pruned) = &step.opening_proof;
        for salt in salts.iter().flatten() {
            assert_eq!(salt.len(), GOLDILOCKS_D3_W12_ZK_SALT_ELEMS);
            out.salts.push(salt.iter().copied().map(base).collect());
        }
        out.digests
            .extend(pruned.sibling_hashes.iter().map(|d| d.map(base)));
    }
    out.ext_values
        .extend(fri.final_poly.iter().copied().map(ext));
    out.elements += DIGEST * out.digests.len()
        + out.salts.iter().map(Vec::len).sum::<usize>()
        + 3 * (out.ext_values.len() + out.terminals.len())
        + out.base_values.len()
        + ZkStatement::LEN;
    out
}

fn salt() -> Salt {
    fresh_salt().expect("OS entropy")
}

/// `a` and `b` have no element in common; returns `a`'s size.
fn assert_disjoint<T: Ord + Clone + std::fmt::Debug>(what: &str, a: &[T], b: &[T]) -> usize {
    assert!(!a.is_empty(), "{what}: nothing to compare");
    let a_set: BTreeSet<_> = a.iter().cloned().collect();
    let shared: Vec<_> = b.iter().filter(|x| a_set.contains(x)).collect();
    assert!(
        shared.is_empty(),
        "{what}: {} of {} values shared, e.g. {:?}",
        shared.len(),
        b.len(),
        shared.first()
    );
    a.len()
}

fn terminal_sum(proof: &WrapProof) -> EF {
    proof
        .proof
        .lookup_terminals
        .iter()
        .flatten()
        .map(|t| t.0)
        .sum()
}

/// Checks every K's wrap must pass: exactly the root's values, nothing else, each changed value
/// rejected; tables padded to the hiding budget; the ledger's bound.
fn check_wrap(tree: &ProvedTree, wrapped: &Wrapped) {
    let verifier = wrapped.prover.verifier();
    let proof = &wrapped.proof.proof;
    let root = tree.fx.root_outputs();
    let opening = &wrapped.proof.opening;
    assert_eq!(opening.n, root.n);
    let expected = ZkStatement {
        formula_commitment: opening.commitment(&root.formula_root),
        num_shards: root.num_shards,
    };
    assert_eq!(wrapped.proof.statement, expected);
    verifier.verify(proof, &expected).unwrap();
    for slot in 0..ZkStatement::LEN {
        let mut wrong = expected.to_statement();
        wrong[slot] += F::ONE;
        assert!(
            verifier.verify_values(proof, &wrong).is_err(),
            "slot {slot} changed"
        );
    }
    let mut wrong_k = expected.clone();
    wrong_k.num_shards += 1;
    assert!(verifier.verify(proof, &wrong_k).is_err());
    assert!(verifier.verify_values(proof, &[]).is_err());
    assert!(
        verifier
            .verify_values(proof, &expected.to_statement()[..ZkStatement::LEN - 1])
            .is_err()
    );
    // The root's own values (formula root, n, K) are not the wrap's statement.
    assert!(verifier.verify_values(proof, &root.to_statement()).is_err());
    // Another salt gives another commitment, which the proof does not verify against.
    let other = ZkStatement {
        formula_commitment: lrup_recursion::formula::formula_commitment(
            &root.formula_root,
            root.n,
            &salt(),
        ),
        ..expected.clone()
    };
    assert!(verifier.verify(proof, &other).is_err());

    // Every table at or above the hiding budget's power of two, then doubled by the hiding PCS.
    let min_bits = OuterZkConfig::PRODUCTION
        .min_trace_height()
        .trailing_zeros() as usize;
    assert!(
        proof.proof.degree_bits.iter().all(|&b| b > min_bits),
        "{:?}",
        proof.proof.degree_bits
    );
    assert!(proof.proof.commitments.random.is_some());
    let shape = wrap_shape(proof);
    shape
        .check_within(&ShapeBound::OUTER_WRAP)
        .unwrap_or_else(|e| panic!("outside the ledger's outer-wrap bound: {e}"));
    eprintln!("K = {} wrap shape: {shape:?}", tree.fx.num_shards());
    assert_eq!(terminal_sum(proof), EF::ZERO);
}

// ---------------------------------------------------------------------------------------------
// Tests

/// The production parameters reach 140 bits at rate 1/8; the hiding budget is 298 values, so
/// every table is padded to 512 rows.
#[test]
fn outer_config_parameters() {
    let config = OuterZkConfig::PRODUCTION;
    let p = config.params();
    assert_eq!(
        (
            p.log_blowup,
            p.num_queries,
            p.query_pow_bits,
            p.max_log_arity
        ),
        (3, 143, 22, 3)
    );
    assert_eq!(p.num_random_codewords, 3);
    let fri = Fri::from_zk(p);
    assert!(fri.bits() >= TARGET_BITS, "{}", fri.bits());
    assert!(
        Fri {
            num_queries: 142,
            ..fri
        }
        .bits()
            < TARGET_BITS,
        "143 is the fewest queries at rate 1/8"
    );
    assert_eq!(config.hiding_budget(), 2 * (143 + 3 * 2));
    assert_eq!(config.min_trace_height(), 512);
    let packing = config.table_packing().unwrap();
    assert_eq!(packing.min_trace_height(), 512);
    config.proving_config().expect("OS entropy is available");
    assert!(
        OuterZkConfig::new(p3_circuit_prover::config::GoldilocksD3W12ZkParams {
            num_random_codewords: 2,
            ..p
        })
        .is_err()
    );
}

/// K = 2: the wrap proof verifies natively against the wrap key with exactly the root's values.
#[test]
fn k2_wrap_states_exactly_the_root_values() {
    let tree = k2();
    check_wrap(tree, k2_wrapped());
    // The root's own verifier key and the wrap's are different relations.
    assert_eq!(
        k2_wrapped()
            .prover
            .verifier()
            .relation()
            .trace_degree_bits()
            .len(),
        k2_wrapped().proof.proof.proof.degree_bits.len()
    );
}

/// K = 2: three wrap proofs of the same root proof (two from one preparation, one from an
/// independent preparation with fresh OS seeds) share one key and nothing else.
#[test]
fn k2_wraps_share_nothing() {
    let tree = k2();
    let first = k2_wrapped();
    let (second, other_prover, other) = {
        let _guard = hiding_lock();
        let second = first.prover.prove(&tree.root_proof).unwrap();
        let other_prover = WrapProver::new(&tree.root_key, &OuterZkConfig::PRODUCTION).unwrap();
        let other = other_prover.prove(&tree.root_proof).unwrap();
        (second, other_prover, other)
    };
    assert_eq!(first.prover.verifier(), other_prover.verifier());
    // Fresh salts: three commitments to the same root statement, all different.
    let commitments = [
        &first.proof.statement,
        &second.statement,
        &other.statement,
    ]
    .map(|s| s.formula_commitment);
    assert_ne!(commitments[0], commitments[1]);
    assert_ne!(commitments[0], commitments[2]);
    assert_ne!(commitments[1], commitments[2]);
    first
        .prover
        .verifier()
        .verify(&other.proof, &other.statement)
        .unwrap();
    other_prover
        .verifier()
        .verify(&second.proof, &second.statement)
        .unwrap();

    let proofs = [&first.proof.proof, &second.proof, &other.proof];
    let walks: Vec<Disclosed> = proofs.iter().map(|p| disclosed(p)).collect();
    for p in proofs {
        assert_eq!(terminal_sum(p), EF::ZERO, "the terminals cancel");
    }
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        let (a, b) = (&walks[i], &walks[j]);
        let counts = [
            assert_disjoint(
                "commitment roots and Merkle digests",
                &a.digests,
                &b.digests,
            ),
            assert_disjoint("salts", &a.salts, &b.salts),
            assert_disjoint(
                "out-of-domain, random-codeword, FRI values",
                &a.ext_values,
                &b.ext_values,
            ),
            assert_disjoint("LogUp terminals", &a.terminals, &b.terminals),
            assert_disjoint("query rows", &a.base_values, &b.base_values),
        ];
        eprintln!(
            "wraps {i}, {j}: disjoint digests {}, salts {}, extension values {}, terminals {}, \
             query values {}",
            counts[0], counts[1], counts[2], counts[3], counts[4]
        );
    }
}

/// The wrap's shape and key are functions of the root key: a second K = 2 certificate with other
/// cuts (other `id_end`s, digests, shared pair and proofs) but the same shard shapes gives the same
/// root key and the same wrap key, and its wrap proof has the first's shape.
#[test]
fn wrap_shape_is_witness_independent() {
    let (a, b) = (k2(), k2_other_cut());
    assert_ne!(a.fx.spec(0).id_end, b.fx.spec(0).id_end);
    assert_ne!(a.fx.native.bindings_root, b.fx.native.bindings_root);
    // The same root circuit and key.
    let pre = |k: &ChildKey| {
        k.verifier()
            .common_data()
            .preprocessed
            .as_ref()
            .unwrap()
            .commitment
            .roots()
            .to_vec()
    };
    assert_eq!(pre(&a.root_key), pre(&b.root_key));
    assert_eq!(
        a.root_key.verifier().relation(),
        b.root_key.verifier().relation()
    );
    // The root statements agree (one formula, one K); the witnesses differ.
    assert_eq!(a.root_proof.statement, b.root_proof.statement);
    assert_ne!(
        a.root_proof.proof.proof.commitments.main,
        b.root_proof.proof.proof.commitments.main
    );

    // The same wrap key, from either tree's root key (and its own reference proof).
    let config = OuterZkConfig::PRODUCTION;
    let key_b = WrapVerifier::recompute(&b.root_key, &config).unwrap();
    let wrapped = k2_wrapped();
    assert_eq!(wrapped.prover.verifier(), &key_b);

    // Wrap the other root under the first tree's prover: verifies under both keys, same shape.
    let other = {
        let _guard = hiding_lock();
        wrapped.prover.prove(&b.root_proof).unwrap()
    };
    let b_root = b.fx.root_outputs();
    assert_eq!(
        other.statement.formula_commitment,
        other.opening.commitment(&b_root.formula_root)
    );
    key_b.verify(&other.proof, &other.statement).unwrap();
    let (pa, pb) = (&wrapped.proof.proof, &other.proof);
    assert_eq!(pa.proof.degree_bits, pb.proof.degree_bits);
    assert_eq!(pa.rows, pb.rows);
    assert_eq!(pa.table_packing, pb.table_packing);
    let npo = |p: &WrapProof| -> Vec<(String, usize)> {
        p.non_primitives
            .iter()
            .map(|e| (e.op_type.to_string(), e.rows))
            .collect()
    };
    assert_eq!(npo(pa), npo(pb));
    assert_eq!(wrap_shape(pa), wrap_shape(pb));
    // The wrap circuit itself, built from either key, executes either root proof: its witness
    // is all that differs.
    let circuit_b = WrapCircuit::build(&b.root_key).unwrap();
    assert_eq!(
        circuit_b.circuit.ops.len(),
        wrapped.prover.circuit().circuit.ops.len()
    );
    circuit_b.run(&a.root_proof, &salt()).unwrap();
}

/// K = 5: the wrap verifies with exactly the root's values; the K = 2 and K = 5 wrap keys differ
/// and refuse each other's proofs.
#[test]
fn k5_wrap_verifies() {
    let tree = k5();
    let wrapped = k5_wrapped();
    check_wrap(tree, wrapped);
    let k2w = k2_wrapped();
    assert_ne!(wrapped.prover.verifier(), k2w.prover.verifier());
    assert!(
        wrapped
            .prover
            .verifier()
            .verify(&k2w.proof.proof, &k2w.proof.statement)
            .is_err()
    );
    assert!(
        k2w.prover
            .verifier()
            .verify(&wrapped.proof.proof, &wrapped.proof.statement)
            .is_err()
    );
}

fn short(e: &WrapError) -> String {
    let s = e.to_string();
    s[..s.len().min(160)].to_owned()
}

/// A tampered or wrong root proof is refused natively and, packed anyway, rejected when the wrap
/// circuit executes (no witness exists); a non-root key does not build a wrap.
#[test]
fn tampered_root_is_rejected() {
    let tree = k2();
    let circuit = WrapCircuit::build(&tree.root_key).unwrap();
    let key = tree.root_key.verifier();
    let salt = salt();
    circuit
        .run(&tree.root_proof, &salt)
        .expect("the honest root runs");

    // The root claiming other public values (each slot).
    for slot in 0..RootOutputs::LEN {
        let mut forged = tree.root_proof.clone();
        forged.statement[slot] += F::ONE;
        let e = circuit
            .run(&forged, &salt)
            .expect_err("a forged root statement");
        assert!(matches!(e, WrapError::Node(NodeError::Child(_))), "{e}");
        let e = circuit
            .run_with_authority(key, &forged, &salt)
            .expect_err("a forged root statement, packed anyway");
        if slot == 0 {
            eprintln!("forged root statement, packed anyway: {}", short(&e));
        }
    }

    // A root proof with a changed opened value (re-proved, so it can be changed).
    let mut proof = clone_root_proof(tree);
    proof.proof.opened_values.instances[0]
        .base_opened_values
        .trace_local[0] += EF::ONE;
    let tampered = Subtree {
        proof: Arc::new(proof),
        statement: tree.root_proof.statement.clone(),
    };
    let e = circuit
        .run(&tampered, &salt)
        .expect_err("a changed opening");
    assert!(matches!(e, WrapError::Node(NodeError::Child(_))), "{e}");
    let e = circuit
        .run_with_authority(key, &tampered, &salt)
        .expect_err("a changed opening, packed anyway");
    eprintln!("changed root opening, packed anyway: {}", short(&e));

    // Proofs of other circuits: a K = 5 node and the K = 5 root in the K = 2 wrap; the K = 2 root
    // in the K = 5 wrap.
    let k5 = k5();
    let node = &k5.nodes[&(0, 4)];
    let e = circuit.run(node, &salt).expect_err("a node proof");
    assert!(matches!(e, WrapError::Node(NodeError::Child(_))), "{e}");
    let e = circuit
        .run(&k5.root_proof, &salt)
        .expect_err("another K's root");
    assert!(matches!(e, WrapError::Node(NodeError::Child(_))), "{e}");
    match circuit.run_with_authority(k5.root_key.verifier(), &k5.root_proof, &salt) {
        Err(e) => eprintln!("K = 5 root in the K = 2 wrap, packed anyway: {}", short(&e)),
        Ok(_) => panic!("another K's root executed"),
    }
    let circuit5 = WrapCircuit::build(&k5.root_key).unwrap();
    match circuit5.run_with_authority(key, &tree.root_proof, &salt) {
        Err(e) => eprintln!("K = 2 root in the K = 5 wrap, packed anyway: {}", short(&e)),
        Ok(_) => panic!("another K's root executed"),
    }

    // Only a root key builds a wrap.
    assert!(matches!(
        WrapCircuit::build(&tree.root_children[0]),
        Err(WrapError::NotRoot)
    ));
    // A root key is not a node's child.
    assert!(matches!(
        NodeCircuit::build(&[&tree.root_key, &tree.root_key], NodeRole::Inner),
        Err(NodeError::Shape(_))
    ));
}

/// The root proof again, owned (proved once more from the root's children).
fn clone_root_proof(tree: &ProvedTree) -> p3_circuit_prover::BatchStarkProof<D3Config> {
    let inputs: Vec<&Subtree> = tree.root_inputs.iter().collect();
    let proved = prove(&tree.root, &inputs);
    assert_eq!(proved.subtree.statement, tree.root_proof.statement);
    Arc::try_unwrap(proved.subtree.proof).unwrap_or_else(|_| panic!("a fresh proof is unshared"))
}

/// The wrap key is a deterministic function of the root key: built twice (and by the prover),
/// the same preprocessed commitment and relation.
#[test]
fn wrap_key_is_recomputable() {
    let tree = k2();
    let config = OuterZkConfig::PRODUCTION;
    let a = WrapVerifier::recompute(&tree.root_key, &config).unwrap();
    let b = WrapVerifier::recompute(&tree.root_key, &config).unwrap();
    assert_eq!(a, b);
    assert_eq!(a.preprocessed_root(), b.preprocessed_root());
    assert_eq!(&a, k2_wrapped().prover.verifier());
    eprintln!("K = 2 wrap key: {a:?}");
}
