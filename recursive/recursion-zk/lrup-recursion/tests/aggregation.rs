//! The aggregation tree (`lrup_recursion::{tree, node}`) on the K = 2 and K = 5
//! fixtures.
//!
//! - Gadgets (fast, no proofs): the in-circuit `MyCompress` and cross-shard transcript match
//!   native; each node and root relation, alone, rejects its violation in circuit and in the
//!   native mirror.
//! - The multiplicity bound: the leaf shapes' weights equal lrup's native terms; the
//!   fixtures' maximum K.
//! - Trees (proofs at `FriParams::RECURSION_PROVISIONAL`, or the preset named by
//!   `LRUP_RECURSION_PRESET`, `FriParams::recursion_from_env`): every leaf and node of K = 2 and
//!   K = 5 proved, the root verified natively against its verifying key with exactly the root's public
//!   values, any changed value rejected; the relation negatives on real proofs.

use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

use lrup_backend_p3::binding_tree::BindingHasher;
use lrup_backend_p3::{ShardSpec, ShardedCertificate, ShardedVerification, verify_sharded_parts};
use lrup_recursion::config::{D3Config, DIGEST, EF, F, FriParams, inner_common, inner_proof};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::leaf::{
    LeafCircuit, LeafOutputs, LeafShape, LeafWitness, MAX_ID_BITS, check_single_source,
    leaf_bus_layout, statement_values,
};
use lrup_recursion::ledger::{ProofShape, ShapeBound};
use lrup_recursion::mono::prove_layer_with_statement;
use lrup_recursion::node::{
    ChildKey, NodeCircuit, NodeError, NodeRole, ProvedSubtree, RelationError, RootOutputs, Subtree,
    SubtreeOutputs, SubtreeTargets, assert_equal, combine, compress, constrain_node,
    constrain_root, max_shards, multiplicity_bound, root_outputs,
};
use lrup_recursion::shard::shard_query_paths;
use lrup_recursion::statement::{ShardStatement, shard_statements, statement_bus_layout};
use lrup_recursion::tree::Tree;
use p3_batch_stark::{BatchProof, BusLayout, CommonData, SharedLookupChallenges};
use p3_circuit::tables::Traces;
use p3_circuit::{Circuit, CircuitBuilder, StatementExport};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_recursion::{FriRecursionConfig, Target};

// ---------------------------------------------------------------------------------------------
// Fixtures

/// One sharded fixture, verified natively.
struct Fixture {
    /// The serialized certificate (decoded again whenever a test needs an owned proof).
    bytes: Vec<u8>,
    statements: Vec<ShardStatement>,
    layout: BusLayout,
    native: ShardedVerification,
    num_clauses: usize,
}

impl Fixture {
    fn load(fixture: Hole7) -> Self {
        Self::from_bytes(std::fs::read(fixture.path()).unwrap())
    }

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

    fn shared(&self) -> SharedLookupChallenges<EF> {
        SharedLookupChallenges {
            alpha: self.native.alpha,
            beta: self.native.beta,
            layout: self.layout.clone(),
        }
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

    /// Shard `i`'s leaf statement: the native verifier's values.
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

    /// The whole tree's combined statement, natively.
    fn top(&self) -> SubtreeOutputs {
        let tree = Tree::rfc6962(self.num_shards()).unwrap();
        tree.fold(&mut |i| self.expected(i), &mut |_, l, r| {
            combine(&l, &r).unwrap()
        })
    }
}

fn layer_config() -> D3Config {
    D3Config::recursion_layer(FriParams::recursion_from_env()).unwrap()
}

// ---------------------------------------------------------------------------------------------
// Gadget circuits (no proofs)

/// A circuit with the given public inputs as statement targets; `f` adds constraints and
/// returns the targets to export.
fn gadget_circuit(
    inputs: usize,
    f: impl FnOnce(&mut CircuitBuilder<EF>, &[Target]) -> Vec<Target>,
) -> Circuit<EF> {
    let mut b = CircuitBuilder::<EF>::new();
    D3Config::lrup_inner()
        .prepare_circuit_for_verification(&mut b)
        .unwrap();
    let targets: Vec<Target> = (0..inputs)
        .map(|_| b.alloc_public_input("gadget input"))
        .collect();
    let out = f(&mut b, &targets);
    let exports: Vec<StatementExport> = out.into_iter().map(StatementExport::Base).collect();
    b.set_statement_exports::<F>(&exports).unwrap();
    let circuit = b.build().unwrap();
    check_single_source(&circuit).expect("no aliased Const/Public witness");
    circuit
}

/// Execute with base public inputs; the Statement values or the execution error.
fn exec(circuit: &Circuit<EF>, public: &[F]) -> Result<Vec<F>, String> {
    let mut runner = circuit.runner();
    let public: Vec<EF> = public.iter().map(|&v| EF::from(v)).collect();
    runner
        .set_public_inputs(&public)
        .map_err(|e| format!("{e:?}"))?;
    let traces = runner.run().map_err(|e| format!("{e:?}"))?;
    Ok(statement_values(&traces).unwrap())
}

/// The in-circuit compression is `MyCompress`, both argument orders.
#[test]
fn compress_matches_my_compress() {
    let circuit = gadget_circuit(2 * DIGEST, |b, t| {
        let l: [Target; DIGEST] = t[..DIGEST].try_into().unwrap();
        let r: [Target; DIGEST] = t[DIGEST..].try_into().unwrap();
        compress(b, &l, &r).unwrap().to_vec()
    });
    let h = BindingHasher::new();
    let l: [F; DIGEST] = core::array::from_fn(|i| F::from_u64(0xdead_0000 + i as u64));
    let r: [F; DIGEST] = core::array::from_fn(|i| F::from_u64(u64::MAX - 1000 * i as u64));
    for (a, b) in [(l, r), (r, l)] {
        let input: Vec<F> = a.iter().chain(&b).copied().collect();
        assert_eq!(exec(&circuit, &input).unwrap(), h.node(a, b).to_vec());
    }
}

/// The node circuit's relations on two statements (50 public inputs).
fn node_gadget() -> Circuit<EF> {
    gadget_circuit(2 * SubtreeOutputs::LEN, |b, t| {
        let l = SubtreeTargets::from_flat(&t[..SubtreeOutputs::LEN]).unwrap();
        let r = SubtreeTargets::from_flat(&t[SubtreeOutputs::LEN..]).unwrap();
        constrain_node(b, &l, &r).unwrap().flat()
    })
}

/// The root's checks on one statement for `k` shards.
fn root_gadget(k: usize) -> Circuit<EF> {
    gadget_circuit(SubtreeOutputs::LEN, |b, t| {
        let top = SubtreeTargets::from_flat(t).unwrap();
        constrain_root(b, &top, k, &leaf_bus_layout(), 0).unwrap()
    })
}

fn pair(l: &SubtreeOutputs, r: &SubtreeOutputs) -> Vec<F> {
    let mut v = l.to_statement();
    v.extend(r.to_statement());
    v
}

/// Each node relation on real K = 5 statements: the honest pair combines to the native
/// value; each single violation is rejected by the circuit and named by the native mirror.
#[test]
fn node_relations_reject_each_violation() {
    let fx = Fixture::load(Hole7::K5);
    let node = node_gadget();
    let (l, r) = (fx.expected(2), fx.expected(3));
    let honest = combine(&l, &r).unwrap();
    assert_eq!(exec(&node, &pair(&l, &r)).unwrap(), honest.to_statement());
    // Shard 0 and 1, and the two pairs: the node's outputs compose.
    let a = combine(&fx.expected(0), &fx.expected(1)).unwrap();
    assert_eq!(
        exec(&node, &pair(&a, &honest)).unwrap(),
        combine(&a, &honest).unwrap().to_statement()
    );

    let cases: Vec<(&str, SubtreeOutputs, SubtreeOutputs, RelationError)> = vec![
        (
            "mismatched alpha",
            l.clone(),
            {
                let mut r = r.clone();
                r.alpha += EF::ONE;
                r
            },
            RelationError::SharedPairMismatch,
        ),
        (
            "mismatched beta",
            l.clone(),
            {
                let mut r = r.clone();
                r.beta += EF::from_basis_coefficients_slice(&[F::ZERO, F::ONE, F::ZERO]).unwrap();
                r
            },
            RelationError::SharedPairMismatch,
        ),
        (
            "broken id chain",
            l.clone(),
            {
                let mut r = r.clone();
                r.id_start += 1;
                r
            },
            RelationError::Contiguity {
                left_id_end: l.id_end,
                right_id_start: r.id_start + 1,
            },
        ),
        (
            "reordered",
            r.clone(),
            l.clone(),
            RelationError::Contiguity {
                left_id_end: r.id_end,
                right_id_start: l.id_start,
            },
        ),
        (
            "non-final shard marked final (left)",
            {
                let mut l = l.clone();
                l.is_final = true;
                l
            },
            r.clone(),
            RelationError::LeftIsFinal,
        ),
        (
            "T_input on the right",
            l.clone(),
            {
                let mut r = r.clone();
                r.with_input = true;
                r
            },
            RelationError::RightHasInput,
        ),
    ];
    for (name, l, r, error) in cases {
        assert_eq!(combine(&l, &r), Err(error), "{name}: native mirror");
        let e = exec(&node, &pair(&l, &r)).expect_err(name);
        eprintln!("{name}: rejected in circuit: {}", &e[..e.len().min(120)]);
    }
}

/// The root checks on the real K = 5 tree statement: the transcript recomputes the
/// native (alpha, beta) for K and the binding root, and each single violation is rejected.
#[test]
fn root_checks_reject_each_violation() {
    let fx = Fixture::load(Hole7::K5);
    let top = fx.top();
    assert_eq!(top.binding_digest, fx.native.bindings_root);
    let k = fx.num_shards();
    let root = root_gadget(k);
    let expected = root_outputs(&top, k, &fx.layout).unwrap();
    assert_eq!(
        expected,
        RootOutputs {
            formula_root: fx.expected(0).preprocessed_root,
            n: u32::try_from(fx.num_clauses).unwrap(),
            num_shards: 5,
        }
    );
    assert_eq!(
        exec(&root, &top.to_statement()).unwrap(),
        expected.to_statement()
    );

    let mutate = |f: &dyn Fn(&mut SubtreeOutputs)| {
        let mut t = top.clone();
        f(&mut t);
        t
    };
    let cases: Vec<(&str, SubtreeOutputs, RelationError)> = vec![
        (
            "non-final last shard",
            mutate(&|t| t.is_final = false),
            RelationError::NotFinal,
        ),
        (
            "no T_input",
            mutate(&|t| t.with_input = false),
            RelationError::NoInput,
        ),
        (
            "non-zero terminal sum",
            mutate(&|t| t.terminal_sum += EF::ONE),
            RelationError::TerminalSumNonZero,
        ),
        (
            "mismatched alpha",
            mutate(&|t| t.alpha += EF::ONE),
            RelationError::SharedPairNotDrawn,
        ),
        (
            "mismatched beta",
            mutate(&|t| t.beta += EF::ONE),
            RelationError::SharedPairNotDrawn,
        ),
        (
            "another binding root",
            mutate(&|t| t.binding_digest[3] += F::ONE),
            RelationError::SharedPairNotDrawn,
        ),
        (
            "id_end at 2^29",
            mutate(&|t| t.id_end = 1 << MAX_ID_BITS),
            RelationError::IdRange,
        ),
        (
            "id_start 0",
            mutate(&|t| t.id_start = 0),
            RelationError::IdRange,
        ),
    ];
    for (name, t, error) in cases {
        assert_eq!(
            root_outputs(&t, k, &fx.layout),
            Err(error),
            "{name}: native mirror"
        );
        let e = exec(&root, &t.to_statement()).expect_err(name);
        eprintln!("{name}: rejected in circuit: {}", &e[..e.len().min(120)]);
    }

    // Wrong K: the same statement under a root for 4 or 6 shards draws another pair.
    for wrong in [4, 6] {
        assert_eq!(
            root_outputs(&top, wrong, &fx.layout),
            Err(RelationError::SharedPairNotDrawn)
        );
        let e = exec(&root_gadget(wrong), &top.to_statement()).expect_err("wrong K");
        eprintln!(
            "K = {wrong}: rejected in circuit: {}",
            &e[..e.len().min(120)]
        );
    }
}

/// The K = 2 tree's statement through the root gadget too (its own pair).
#[test]
fn k2_root_transcript_matches_native() {
    let fx = Fixture::load(Hole7::K2);
    let top = fx.top();
    assert_eq!(top.binding_digest, fx.native.bindings_root);
    let expected = root_outputs(&top, 2, &fx.layout).unwrap();
    assert_eq!(
        exec(&root_gadget(2), &top.to_statement()).unwrap(),
        expected.to_statement()
    );
}

/// The leaf shapes' multiplicity weights are lrup's native `Σ w·h` terms, and the
/// fixtures' trees are within the bound; the maximum K for K = 5's shapes.
#[test]
fn multiplicity_bound_matches_native() {
    for fixture in [Hole7::K2, Hole7::K5] {
        let fx = Fixture::load(fixture);
        let mut total = 0u128;
        for i in 0..fx.num_shards() {
            let (proof, _) = fx.shard(i);
            let common = fx.statements[i].common(&proof.degree_bits);
            let native: u128 = common
                .lookups
                .iter()
                .zip(&proof.degree_bits)
                .map(|(l, &bits)| u128::from(l.total_count_weight()) << bits)
                .sum();
            assert_eq!(
                fx.shape(i).multiplicity_weight(),
                native,
                "{fixture:?} shard {i}"
            );
            total += native;
        }
        multiplicity_bound(total).unwrap();
        eprintln!(
            "{fixture:?}: sum w*h = {total} (2^{:.1})",
            (total as f64).log2()
        );
    }
    let fx = Fixture::load(Hole7::K5);
    let (w0, wm) = (
        fx.shape(0).multiplicity_weight(),
        fx.shape(1).multiplicity_weight(),
    );
    let k = max_shards(w0, wm).unwrap();
    eprintln!(
        "K5 shapes: shard 0 {w0}, middle {wm}: max K = {k} (2^{:.1})",
        (k as f64).log2()
    );
    let p = u128::from(F::ORDER_U64);
    assert!(w0 + (k - 1) * wm < p && w0 + k * wm >= p);
    assert!(multiplicity_bound(p).is_err());
}

// ---------------------------------------------------------------------------------------------
// Trees (proofs)

/// A proved tree: every leaf and node, the circuits and keys.
struct Forest {
    fx: Fixture,
    leaves: Vec<Subtree>,
    /// Per shard: its leaf variant's key.
    leaf_keys: Vec<ChildKey>,
    /// By subtree class (`Tree::kind`): the inner node's circuit and key.
    nodes: HashMap<String, (NodeCircuit, ChildKey)>,
    /// By subtree `(start, len)`: the proved node.
    proved: HashMap<(usize, usize), Subtree>,
    root: NodeCircuit,
    root_proof: ProvedSubtree,
}

impl Forest {
    fn node(&self, kind: &str) -> &NodeCircuit {
        &self.nodes[kind].0
    }

    fn key(&self, kind: &str) -> &ChildKey {
        &self.nodes[kind].1
    }

    fn subtree(&self, start: usize, len: usize) -> &Subtree {
        if len == 1 {
            &self.leaves[start]
        } else {
            &self.proved[&(start, len)]
        }
    }
}

/// Prove `circuit` on `traces` against `statement`, and check the proof's shape against the
/// error ledger's recursion-layer bound (`tests/ledger.rs`), which covers every proof.
fn prove_stage(
    label: &str,
    circuit: &Circuit<EF>,
    traces: &Traces<EF>,
    statement: Vec<F>,
) -> ProvedSubtree {
    let layer = prove_layer_with_statement(&layer_config(), circuit, traces, &statement)
        .unwrap_or_else(|e| panic!("{label}: {e}"));
    ProofShape::of(
        &layer.proof.proof,
        &layer.proof.stark_common,
        layer_config().params().log_blowup,
    )
    .check_within(&ShapeBound::RECURSION)
    .unwrap_or_else(|e| panic!("{label}: outside the ledger's recursion bound: {e}"));
    ProvedSubtree::new(layer, statement)
}

fn build_forest(fx: Fixture) -> Forest {
    let inner = D3Config::lrup_inner();
    let k = fx.num_shards();

    // Leaves: one circuit per shape; one key per variant (from its first proof).
    let mut circuits: Vec<LeafCircuit> = Vec::new();
    let mut variant_keys: Vec<ChildKey> = Vec::new();
    let mut leaves = Vec::with_capacity(k);
    let mut leaf_keys = Vec::with_capacity(k);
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
        let paths = shard_query_paths(
            &inner,
            &st.airs,
            &st.public_values,
            &proof,
            &common,
            &fx.shared(),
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
        let proved = prove_stage(
            &format!("leaf {i}"),
            &circuits[at].circuit,
            &traces,
            statement,
        );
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
    }
    drop(circuits);

    // Nodes, bottom-up; one circuit per subtree class; the root last.
    let tree = Tree::rfc6962(k).unwrap();
    let variant = |i: usize| usize::from(i != 0);
    let mut nodes: HashMap<String, (NodeCircuit, ChildKey)> = HashMap::new();
    let mut proved: HashMap<(usize, usize), Subtree> = HashMap::new();
    let mut root = None;
    tree.fold(
        &mut |i| (leaves[i].clone(), leaf_keys[i].clone()),
        &mut |t, (l, lk), (r, rk)| {
            let is_root = t.len() == k;
            let kind = t.kind(&variant);
            let label = format!(
                "{} {}..{}",
                if is_root { "root" } else { "node" },
                t.start(),
                t.start() + t.len()
            );
            let role = if is_root {
                NodeRole::Root
            } else {
                NodeRole::Inner
            };
            let fresh = (is_root || !nodes.contains_key(&kind)).then(|| {
                NodeCircuit::build(&[&lk, &rk], role).unwrap_or_else(|e| panic!("{kind}: {e}"))
            });
            let circuit = fresh.as_ref().unwrap_or_else(|| &nodes[&kind].0);
            let label = format!("{label} = {}", circuit.label());
            let expected = circuit.expected_statement(&[&l, &r]).unwrap();
            let traces = circuit
                .run(&[&l, &r])
                .unwrap_or_else(|e| panic!("{kind}: {e}"));
            assert_eq!(statement_values(&traces).unwrap(), expected, "{kind}");
            let p = prove_stage(&label, &circuit.circuit, &traces, expected);
            let key = (!is_root).then(|| circuit.key(&p));
            if is_root {
                let subtree = p.subtree.clone();
                root = Some((fresh.expect("the root is built"), p));
                return (subtree, lk);
            }
            let key = key.expect("an inner node");
            if let Some(c) = fresh {
                nodes.insert(kind.clone(), (c, key.clone()));
            }
            proved.insert((t.start(), t.len()), p.subtree.clone());
            (p.subtree, key)
        },
    );
    let (root, root_proof) = match root {
        Some(root) => root,
        None => {
            // K = 1: a root over shard 0's leaf alone.
            let root = NodeCircuit::build(&[&leaf_keys[0]], NodeRole::Root).unwrap();
            let label = format!("root 0..1 = {}", root.label());
            let expected = root.expected_statement(&[&leaves[0]]).unwrap();
            let traces = root.run(&[&leaves[0]]).unwrap();
            let p = prove_stage(&label, &root.circuit, &traces, expected);
            (root, p)
        }
    };
    Forest {
        fx,
        leaves,
        leaf_keys,
        nodes,
        proved,
        root,
        root_proof,
    }
}

fn k5() -> &'static Forest {
    static FOREST: OnceLock<Forest> = OnceLock::new();
    FOREST.get_or_init(|| build_forest(Fixture::load(Hole7::K5)))
}

fn k2() -> &'static Forest {
    static FOREST: OnceLock<Forest> = OnceLock::new();
    FOREST.get_or_init(|| build_forest(Fixture::load(Hole7::K2)))
}

/// On a proved tree: the root proof verifies against the root's verifying key with
/// exactly the root's public values; any changed value, or a forged proof Statement, is rejected.
fn check_root(forest: &Forest) {
    let fx = &forest.fx;
    let root = &forest.root_proof;
    let expected = RootOutputs {
        formula_root: fx.expected(0).preprocessed_root,
        n: u32::try_from(fx.num_clauses).unwrap(),
        num_shards: u32::try_from(fx.num_shards()).unwrap(),
    };
    assert_eq!(root.subtree.statement, expected.to_statement());
    assert_eq!(
        RootOutputs::from_statement(&root.subtree.statement),
        Some(expected.clone())
    );
    // The formula root is the commitment lrup's verifier recomputes from the CNF.
    let (proof0, _) = fx.shard(0);
    let common0 = fx.statements[0].common(&proof0.degree_bits);
    assert_eq!(
        common0.preprocessed.unwrap().commitment.roots()[0],
        expected.formula_root
    );
    root.verifier
        .verify(&root.subtree.proof, &root.subtree.statement)
        .expect("the root proof verifies natively");
    for slot in 0..RootOutputs::LEN {
        let mut wrong = root.subtree.statement.clone();
        wrong[slot] += F::ONE;
        root.verifier
            .verify(&root.subtree.proof, &wrong)
            .expect_err("a changed public value");
    }
    // Another K, as the verifier would state it.
    let mut wrong_k = expected.clone();
    wrong_k.num_shards += 1;
    assert!(
        root.verifier
            .verify(&root.subtree.proof, &wrong_k.to_statement())
            .is_err()
    );
    // A leaf's verifying key does not accept the root proof.
    assert!(
        forest.leaf_keys[0]
            .verifier()
            .verify(&root.subtree.proof, &root.subtree.statement)
            .is_err()
    );
}

/// K = 2: one root over the two leaves; proves and verifies.
#[test]
fn k2_tree_proves_and_verifies() {
    let forest = k2();
    assert_eq!(forest.root.label(), "R(L0,LM)");
    check_root(forest);
}

/// K = 5: `((0,1),(2,3)),4` with four node circuits; proves and verifies. Every node's
/// statement equals the native fold, and the root's binding root is lrup's B.
#[test]
fn k5_tree_proves_and_verifies() {
    let forest = k5();
    let mut labels: Vec<&str> = forest.nodes.values().map(|(_, k)| k.label()).collect();
    labels.sort();
    assert_eq!(labels, ["N(L0,LM)", "N(LM,LM)", "N(N(L0,LM),N(LM,LM))"]);
    assert_eq!(forest.root.label(), "R(N(N(L0,LM),N(LM,LM)),LM)");
    let top = forest.fx.top();
    assert_eq!(top.binding_digest, forest.fx.native.bindings_root);
    assert_eq!(
        SubtreeOutputs::from_statement(&forest.subtree(0, 4).statement).unwrap(),
        combine(
            &combine(&forest.fx.expected(0), &forest.fx.expected(1)).unwrap(),
            &combine(&forest.fx.expected(2), &forest.fx.expected(3)).unwrap()
        )
        .unwrap()
    );
    check_root(forest);
}

fn expect_run_err(node: &NodeCircuit, inputs: &[&Subtree], name: &str) -> NodeError {
    let e = node.run(inputs).expect_err(name);
    eprintln!("{name}: {}", short(&e));
    e
}

fn short(e: &NodeError) -> String {
    let s = e.to_string();
    s[..s.len().min(160)].to_owned()
}

/// K = 1: hole7 proved as one shard (lrup's sharded prover, in this test), its leaf, and a root
/// over that leaf alone; proves and verifies.
#[test]
fn k1_tree_proves_and_verifies() {
    let lrup = std::fs::read_to_string(lrup_recursion::fixtures::dir().join("hole7.lrup")).unwrap();
    let proof = lrup_core::parse_lrup(&lrup);
    let terminal = proof.lrup_lines.last().unwrap().id;
    let (cert, _) = lrup_backend_p3::prove_sharded(&proof, &[terminal]);
    let forest = build_forest(Fixture::from_bytes(cert.to_bytes()));
    assert_eq!(forest.root.label(), "R(L0)");
    assert!(forest.nodes.is_empty());
    check_root(&forest);
}

/// On the proved K = 5 tree: reordered, dropped and duplicated shards and a broken id
/// chain are rejected in circuit by contiguity (and named by the native mirror); a dropped final
/// shard by the root.
#[test]
fn k5_reordered_dropped_duplicated() {
    let f = k5();
    let s = |i: usize| &f.leaves[i];
    let b = f.node("N(L1,L1)");

    // Reordered: (3, 2) into the (2, 3) node.
    let e = expect_run_err(b, &[s(3), s(2)], "reordered shards");
    assert!(matches!(e, NodeError::Run(_)), "{e}");
    assert!(matches!(
        b.expected_statement(&[s(3), s(2)]),
        Err(NodeError::Relation(RelationError::Contiguity { .. }))
    ));
    // Dropped middle shard: (2, 4), shard 3 missing.
    let e = expect_run_err(b, &[s(2), s(4)], "dropped shard 3");
    assert!(matches!(e, NodeError::Run(_)), "{e}");
    // Duplicated: (2, 2).
    let e = expect_run_err(b, &[s(2), s(2)], "duplicated shard 2");
    assert!(matches!(e, NodeError::Run(_)), "{e}");
    // Final shard in a left slot: (4, ...) cannot follow; (3, 4) is the honest pair.
    assert!(
        b.run(&[s(3), s(4)]).is_ok(),
        "an honest contiguous pair runs"
    );

    // Dropped final shard: a K = 4 root over (0..2, 2..4). Shard 3 is not final, the terminals
    // do not cancel and the pair was drawn for K = 5.
    let root4 = NodeCircuit::build(&[f.key("N(L0,L1)"), f.key("N(L1,L1)")], NodeRole::Root)
        .expect("a K = 4 root builds");
    let (a, bb) = (f.subtree(0, 2), f.subtree(2, 2));
    assert!(matches!(
        root4.expected_statement(&[a, bb]),
        Err(NodeError::Relation(RelationError::NotFinal))
    ));
    let e = expect_run_err(&root4, &[a, bb], "dropped final shard (K = 4 root)");
    assert!(matches!(e, NodeError::Run(_)), "{e}");
}

/// Forged child statements. A boundary moved in both children's statements keeps the
/// id chain contiguous and the native mirror happy, but each child proof binds its own
/// statement: refused natively, and rejected in circuit when packed anyway.
#[test]
fn k5_forged_boundary_is_rejected() {
    let f = k5();
    let b = f.node("N(L1,L1)");
    let mut l = f.leaves[2].clone();
    let mut r = f.leaves[3].clone();
    let base = DIGEST + 3 * 3;
    l.statement[base + 1] += F::ONE; // id_end
    r.statement[base] += F::ONE; // id_start
    assert!(
        b.expected_statement(&[&l, &r]).is_ok(),
        "contiguous by construction"
    );
    let e = expect_run_err(b, &[&l, &r], "forged boundary");
    assert!(matches!(e, NodeError::Child(_)), "{e}");
    let lm = f.leaf_keys[2].verifier();
    let e = b
        .run_with_authorities(&[(lm, &l), (lm, &r)])
        .expect_err("forged statements packed anyway");
    eprintln!("forged boundary, packed anyway: {}", short(&e));

    // Non-final shard marked final: shard 3 claiming is_final in the (3, 4) pair's left slot
    // would be caught by the relation; its own proof already refuses the claim.
    let mut fin = f.leaves[3].clone();
    fin.statement[base + 2] = F::ONE;
    let e = b
        .run_with_authorities(&[(lm, &f.leaves[2]), (lm, &fin)])
        .expect_err("a non-final shard claiming is_final");
    eprintln!("non-final shard marked final, packed anyway: {}", short(&e));
}

/// Each slot accepts exactly one circuit. Swapped subtrees and a proof of the
/// wrong circuit are refused natively; packed anyway, the in-circuit pin of the child's
/// preprocessed commitment (or the allocation shape) rejects them. A node with its subtrees
/// swapped is not a tree node and does not build.
#[test]
fn k5_wrong_circuit_child_is_rejected() {
    let f = k5();
    let c = f.node("N(N(L0,L1),N(L1,L1))");
    let (a, b) = (f.subtree(0, 2), f.subtree(2, 2));
    let ka = f.key("N(L0,L1)").verifier();
    let kb = f.key("N(L1,L1)").verifier();
    assert!(c.run(&[a, b]).is_ok(), "the honest pair runs");

    // Swapped subtrees.
    let e = expect_run_err(c, &[b, a], "swapped subtrees");
    assert!(matches!(e, NodeError::Child(_)), "{e}");
    match c.run_with_authorities(&[(kb, b), (ka, a)]) {
        Err(e) => eprintln!("swapped subtrees, packed anyway: {}", short(&e)),
        Ok(_) => panic!("swapped subtrees executed"),
    }
    let swapped = NodeCircuit::build(&[f.key("N(L1,L1)"), f.key("N(L0,L1)")], NodeRole::Inner);
    assert!(matches!(swapped, Err(NodeError::Shape(_))));

    // A proof of the (0, 1) node's circuit in the (2, 3) slot: same kind of circuit (two leaves),
    // another verifying key.
    let e = expect_run_err(c, &[a, a], "node A's proof in node B's slot");
    assert!(matches!(e, NodeError::Child(_)), "{e}");
    match c.run_with_authorities(&[(ka, a), (ka, a)]) {
        Err(e) => eprintln!(
            "node A's proof in node B's slot, packed anyway: {}",
            short(&e)
        ),
        Ok(_) => panic!("a wrong-circuit child executed"),
    }

    // A shard-0 leaf proof in a middle-leaf slot, and a node proof in a leaf slot (the root's
    // right child is shard 4's leaf).
    let a_node = f.node("N(L0,L1)");
    let e = expect_run_err(
        a_node,
        &[&f.leaves[0], &f.leaves[0]],
        "shard-0 leaf in a middle slot",
    );
    assert!(matches!(e, NodeError::Child(_)), "{e}");
    let l0 = f.leaf_keys[0].verifier();
    match a_node.run_with_authorities(&[(l0, &f.leaves[0]), (l0, &f.leaves[0])]) {
        Err(e) => eprintln!(
            "shard-0 leaf in a middle slot, packed anyway: {}",
            short(&e)
        ),
        Ok(_) => panic!("a wrong-circuit child executed"),
    }
    let top4 = f.subtree(0, 4);
    let e = expect_run_err(&f.root, &[top4, top4], "a node proof in a leaf slot");
    assert!(matches!(e, NodeError::Child(_)), "{e}");
    let kc = f.key("N(N(L0,L1),N(L1,L1))").verifier();
    match f.root.run_with_authorities(&[(kc, top4), (kc, top4)]) {
        Err(e) => eprintln!("a node proof in a leaf slot, packed anyway: {}", short(&e)),
        Ok(_) => panic!("a node proof executed in a leaf slot"),
    }

    // A K = 2 leaf (another fixture: other shapes, other pair) in a K = 5 middle slot.
    let k2 = k2();
    let e = expect_run_err(
        f.node("N(L1,L1)"),
        &[&f.leaves[2], &k2.leaves[1]],
        "K = 2 leaf in K = 5",
    );
    assert!(matches!(e, NodeError::Child(_)), "{e}");
}

/// A stand-in child circuit: its statement is its 25 public inputs, and its program differs
/// from another seed's only in one constant (so the tables, and every proof's shape, are equal).
fn toy_child(seed: u64) -> Circuit<EF> {
    gadget_circuit(SubtreeOutputs::LEN, |b, t| {
        let c = b.define_const(EF::from_u64(seed));
        let w = b.mul(t[0], c);
        let back = b.div(w, c);
        assert_equal(b, back, t[0]);
        t.to_vec()
    })
}

fn prove_toy(circuit: &Circuit<EF>, statement: &[F]) -> ProvedSubtree {
    let mut runner = circuit.runner();
    let public: Vec<EF> = statement.iter().map(|&v| EF::from(v)).collect();
    runner.set_public_inputs(&public).unwrap();
    let traces = runner.run().unwrap();
    let layer = prove_layer_with_statement(&layer_config(), circuit, &traces, statement).unwrap();
    ProvedSubtree::new(layer, statement.to_vec())
}

/// The in-circuit pin of a child's verifying key. Two child circuits of identical
/// shape (one constant apart) prove the same statements; a node built for one rejects the
/// other's proof: natively, and in circuit when packed anyway, where every proof value is
/// consistent and only the pinned preprocessed commitment differs.
#[test]
fn wrong_circuit_of_the_same_shape_fails_the_pin() {
    let fx = Fixture::load(Hole7::K5);
    let (s2, s3) = (fx.expected(2).to_statement(), fx.expected(3).to_statement());
    let (x, y) = (toy_child(7), toy_child(11));
    let (x2, x3, y3) = (prove_toy(&x, &s2), prove_toy(&x, &s3), prove_toy(&y, &s3));
    // Same shape, different keys.
    assert_eq!(
        x3.subtree.proof.rows.iter().collect::<Vec<_>>(),
        y3.subtree.proof.rows.iter().collect::<Vec<_>>()
    );
    assert_eq!(
        x3.subtree.proof.proof.degree_bits,
        y3.subtree.proof.proof.degree_bits
    );
    let (xc, yc) = (x3.verifier.common_data(), y3.verifier.common_data());
    assert_ne!(
        xc.preprocessed.as_ref().unwrap().commitment,
        yc.preprocessed.as_ref().unwrap().commitment
    );
    assert!(x3.verifier.verify(&y3.subtree.proof, &s3).is_err());

    let shape = fx.shape(2);
    let key = ChildKey::leaf(
        &shape,
        x2.verifier.clone(),
        Arc::clone(&x2.subtree.proof),
        s2.clone(),
    );
    let node = NodeCircuit::build(&[&key, &key], NodeRole::Inner).unwrap();
    // The honest pair runs and proves.
    let proved = node
        .prove(&layer_config(), &[&x2.subtree, &x3.subtree])
        .unwrap();
    assert_eq!(
        proved.subtree.statement,
        combine(&fx.expected(2), &fx.expected(3))
            .unwrap()
            .to_statement()
    );
    // The other circuit's proof of the same statement.
    let e = expect_run_err(
        &node,
        &[&x2.subtree, &y3.subtree],
        "same-shape wrong circuit",
    );
    assert!(matches!(e, NodeError::Child(_)), "{e}");
    let e = node
        .run_with_authorities(&[(&x2.verifier, &x2.subtree), (&y3.verifier, &y3.subtree)])
        .expect_err("a same-shape wrong-circuit proof packed anyway");
    eprintln!("same-shape wrong circuit, packed anyway: {}", short(&e));
    assert!(matches!(e, NodeError::Run(_)), "rejected at execution: {e}");
    // ... and the same packing of the right circuit's proof runs.
    assert!(
        node.run_with_authorities(&[(&x2.verifier, &x2.subtree), (&x3.verifier, &x3.subtree)])
            .is_ok()
    );
}

/// A tree node must be the RFC 6962 split: a 4-shard subtree on the right of a 1-shard one, or a
/// root without its T_input leaf first, does not build.
#[test]
fn k5_non_rfc6962_nodes_do_not_build() {
    let f = k5();
    let lm = &f.leaf_keys[1];
    let b = f.key("N(L1,L1)");
    let c = f.key("N(N(L0,L1),N(L1,L1))");
    // 1 + 2: RFC 6962 splits 3 as 2 + 1.
    assert!(matches!(
        NodeCircuit::build(&[lm, b], NodeRole::Inner),
        Err(NodeError::Shape(_))
    ));
    // A root over middle shards only.
    assert!(matches!(
        NodeCircuit::build(&[b, b], NodeRole::Root),
        Err(NodeError::Shape(_))
    ));
    // 4 + 4 with T_input on the right.
    assert!(matches!(
        NodeCircuit::build(&[c, c], NodeRole::Inner),
        Err(NodeError::Shape(_))
    ));
}
