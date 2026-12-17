//! The proof-free key tower (`src/keys.rs`).
//!
//! - shape references: lrup shard proofs synthesized from degree bits equal the fixtures' shard
//!   proofs with every value zeroed, and each layer's shape reference equals its real proofs
//!   zeroed (leaf, node and root);
//! - key equality: the tower derived from the header (and the CNF's T_input height) has exactly
//!   the keys the proof-referenced path derives, for K = 2 and K = 5, and the same wrap key;
//! - verification: a tree proved with the tower's circuits verifies against its root key;
//! - negatives: malformed headers, degree bits and trees over the multiplicity bound are refused.
//!
//! Run in release, one heavy binary at a time.

use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

use lrup_backend_p3::{ShardSpec, ShardedCertificate, ShardedVerification, verify_sharded_parts};
use lrup_core::VerifierInput;
use lrup_recursion::config::{
    ChallengeMmcs, D3Config, DIGEST, FriParams, ValMmcs, inner_common, inner_proof,
};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::keys::{
    KeyError, KeyTower, LineDegreeBits, Retain, TowerHeader, formula_input_degree_bits,
};
use lrup_recursion::leaf::{LeafCircuit, LeafOutputs, LeafShape, LeafWitness, ShapeError};
use lrup_recursion::mono::{layer_verifier, prove_layer_with_statement};
use lrup_recursion::node::{
    ChildKey, NodeCircuit, NodeError, NodeRole, ProvedSubtree, RootOutputs, Subtree, max_shards,
};
use lrup_recursion::outer_zk::{OuterZkConfig, WrapVerifier};
use lrup_recursion::shard::shard_query_paths;
use lrup_recursion::statement::{ShardStatement, shard_statements, statement_bus_layout};
use lrup_recursion::tree::Tree;
use p3_batch_stark::{BatchProof, BusLayout, CommonData, SharedLookupChallenges};
use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_recursion::shape_reference::{
    trusted_batch_shape_reference, zeroed_batch_proof, zeroed_batch_stark_proof,
};

// ---------------------------------------------------------------------------------------------
// Fixtures

struct Fixture {
    bytes: Vec<u8>,
    input: VerifierInput,
    statements: Vec<ShardStatement>,
    layout: BusLayout,
    native: ShardedVerification,
}

impl Fixture {
    fn load(fixture: Hole7) -> Self {
        let bytes = std::fs::read(fixture.path()).unwrap();
        let cert = ShardedCertificate::from_bytes(&bytes).unwrap();
        let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
        let input_id_start = input.id_start as usize - input.clauses.len();
        let native = verify_sharded_parts(&input.clauses, input_id_start, &cert).unwrap();
        let statements = shard_statements(&input, &cert).unwrap();
        let layout = statement_bus_layout(&input).unwrap();
        Self {
            bytes,
            input,
            statements,
            layout,
            native,
        }
    }

    fn k(&self) -> usize {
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

    /// The shape of shard `i`'s proof (the proof-referenced path).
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

    fn shared(&self) -> SharedLookupChallenges<lrup_recursion::config::EF> {
        SharedLookupChallenges {
            alpha: self.native.alpha,
            beta: self.native.beta,
            layout: self.layout.clone(),
        }
    }

    /// The proof header this certificate's prover would write: `K` and each variant's
    /// line-indexed degree bits (every middle shard must share one shape).
    fn header(&self) -> TowerHeader {
        let middle = (self.k() > 1).then(|| {
            let shape = self.shape(1);
            for i in 2..self.k() {
                assert_eq!(self.shape(i), shape, "middle shard {i} has another shape");
            }
            LineDegreeBits::of_shape(&shape)
        });
        TowerHeader {
            num_shards: self.k(),
            shard0: LineDegreeBits::of_shape(&self.shape(0)),
            middle,
        }
    }
}

fn layer() -> D3Config {
    D3Config::recursion_layer(FriParams::recursion_from_env()).unwrap()
}

/// `proof`'s bytes, encoded by lrup's own certificate format (the types are lrup's).
fn encode(proof: BatchProof<D3Config>) -> Vec<u8> {
    let BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    } = proof;
    lrup_backend_p3::Certificate {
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
    }
    .to_bytes()
}

/// The bytes of `proof` with every value zeroed and every multiproof emptied.
fn shape_bytes(proof: &BatchProof<D3Config>) -> Vec<u8> {
    encode(zeroed_batch_proof::<D3Config, ValMmcs, ChallengeMmcs, DIGEST>(proof))
}

/// A readable outline of `proof`'s structure (compared before the bytes, for a legible diff).
fn outline(proof: &BatchProof<D3Config>) -> Vec<String> {
    let c = &proof.commitments;
    let o = &proof.opening_proof;
    let mut out = vec![
        format!("degree_bits {:?}", proof.degree_bits),
        format!(
            "caps main {} perm {:?} quotient {} random {:?}",
            c.main.num_roots(),
            c.permutation.as_ref().map(|p| p.num_roots()),
            c.quotient_chunks.num_roots(),
            c.random.as_ref().map(|p| p.num_roots())
        ),
        format!(
            "terminals {:?} lookup_pow {:?}",
            proof
                .lookup_terminals
                .iter()
                .map(Option::is_some)
                .collect::<Vec<_>>(),
            proof.lookup_pow_witness.is_some()
        ),
    ];
    for (i, inst) in proof.opened_values.instances.iter().enumerate() {
        let b = &inst.base_opened_values;
        out.push(format!(
            "instance {i}: trace {} next {:?} pre {:?} quotient {:?} random {:?} perm {}/{}",
            b.trace_local.len(),
            b.trace_next.as_ref().map(Vec::len),
            b.preprocessed
                .as_ref()
                .map(|p| (p.local.len(), p.next.as_ref().map(Vec::len))),
            b.quotient_chunks.iter().map(Vec::len).collect::<Vec<_>>(),
            b.random.as_ref().map(Vec::len),
            inst.permutation_local.len(),
            inst.permutation_next.len()
        ));
    }
    out.push(format!(
        "fri commits {:?} pows {}",
        o.commit_phase_commits
            .iter()
            .map(|c| c.num_roots())
            .collect::<Vec<_>>(),
        o.commit_pow_witnesses.len()
    ));
    for (n, batch) in o.input_openings.iter().enumerate() {
        out.push(format!(
            "input batch {n}: {} queries, rows {:?}",
            batch.opened_values.len(),
            batch
                .opened_values
                .first()
                .map(|q| q.iter().map(Vec::len).collect::<Vec<_>>())
        ));
    }
    for (n, step) in o.commit_phase_openings.iter().enumerate() {
        out.push(format!(
            "round {n}: {} queries, siblings {:?}",
            step.sibling_values.len(),
            step.sibling_values.first().map(Vec::len)
        ));
    }
    out.push(format!("final poly {}", o.final_poly.len()));
    out
}

/// A layer proof equals its verifier's shape reference once zeroed: the STARK proof byte for
/// byte, the metadata field by field.
fn assert_layer_shape(
    label: &str,
    verifier: &CircuitVerifier<D3Config>,
    real: &BatchStarkProof<D3Config>,
) {
    let (synth, _) = trusted_batch_shape_reference(verifier).unwrap();
    let zeroed = zeroed_batch_stark_proof::<D3Config, ValMmcs, ChallengeMmcs, DIGEST>(
        real,
        verifier.statement_layout().table_instance(),
    );
    assert_eq!(outline(&zeroed.proof), outline(&synth.proof), "{label}");
    assert!(
        shape_bytes(&zeroed.proof) == shape_bytes(&synth.proof),
        "{label}: STARK proof bytes"
    );
    assert_eq!(zeroed.rows, synth.rows, "{label}");
    assert_eq!(zeroed.table_packing, synth.table_packing, "{label}");
    assert_eq!(zeroed.alu_variant, synth.alu_variant, "{label}");
    assert_eq!(zeroed.ext_degree, synth.ext_degree, "{label}");
    assert_eq!(zeroed.w_binomial, synth.w_binomial, "{label}");
    assert_eq!(
        zeroed.alu_quintic_trinomial, synth.alu_quintic_trinomial,
        "{label}"
    );
    assert_eq!(
        zeroed.non_primitives.len(),
        synth.non_primitives.len(),
        "{label}"
    );
    for (a, b) in zeroed.non_primitives.iter().zip(&synth.non_primitives) {
        assert_eq!(
            (&a.op_type, a.rows, a.lanes, a.air_variant, &a.public_values),
            (&b.op_type, b.rows, b.lanes, b.air_variant, &b.public_values),
            "{label}: non-primitive manifest"
        );
    }
}

fn assert_same_key(label: &str, derived: &ChildKey, proved: &ChildKey) {
    assert!(derived.is_shape_only(), "{label}");
    assert!(!proved.is_shape_only(), "{label}");
    assert!(
        derived.same_key(proved),
        "{label}: derived {derived:?} differs from proof-derived {proved:?}"
    );
}

// ---------------------------------------------------------------------------------------------
// Shape references (cheap)

/// Every fixture shard proof, zeroed, is byte for byte the shard shape reference synthesized
/// from its degree bits; and T_input's degree bits are the formula's.
#[test]
fn shard_shape_references_equal_zeroed_fixture_proofs() {
    for fixture in [Hole7::K2, Hole7::K5] {
        let fx = Fixture::load(fixture);
        assert_eq!(
            formula_input_degree_bits(&fx.input),
            fx.shard(0).0.degree_bits[0],
            "{fixture:?}: T_input's height is the formula's"
        );
        for i in 0..fx.k() {
            let (real, _) = fx.shard(i);
            let with_input = fx.spec(i).with_input;
            let derived = LeafShape::from_degree_bits(with_input, &real.degree_bits).unwrap();
            assert_eq!(
                outline(&real),
                outline(derived.reference()),
                "{fixture:?} shard {i}"
            );
            assert!(
                shape_bytes(&real) == shape_bytes(derived.reference()),
                "{fixture:?} shard {i}: bytes"
            );
            assert_eq!(derived, fx.shape(i), "{fixture:?} shard {i}");
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Negatives (no proving)

#[test]
fn malformed_headers_and_degree_bits_are_refused() {
    let fx = Fixture::load(Hole7::K2);
    let header = fx.header();
    let input = formula_input_degree_bits(&fx.input);
    let layer = layer();
    let derive =
        |h: &TowerHeader, input: usize| KeyTower::derive(h, input, &layer, Retain::KeysOnly);

    // Wrong table count for a variant.
    assert!(matches!(
        LineDegreeBits::from_slice(&[10, 10]),
        Err(KeyError::Header(_))
    ));
    assert!(matches!(
        LineDegreeBits::from_slice(&[10, 10, 10, 10]),
        Err(KeyError::Header(_))
    ));
    // Wrong AIR counts reach the shape constructor as instance-count errors.
    let real = fx.shard(1).0.degree_bits;
    assert!(matches!(
        LeafShape::from_degree_bits(true, &real),
        Err(ShapeError::InstanceCount {
            expected: 5,
            got: 4
        })
    ));
    // T_range not at 2^20.
    let mut range = real.clone();
    *range.last_mut().unwrap() = 16;
    assert!(matches!(
        LeafShape::from_degree_bits(false, &range),
        Err(ShapeError::DegreeBits(_))
    ));
    // Out of the inner PCS's height bounds.
    for bad in [40usize, 64, usize::MAX] {
        let mut h = header;
        h.middle.as_mut().unwrap().hint = bad;
        assert!(
            matches!(
                derive(&h, input),
                Err(KeyError::Shape(ShapeError::DegreeBits(_)))
            ),
            "hint degree bits {bad}"
        );
    }
    assert!(matches!(
        derive(&header, 40),
        Err(KeyError::Shape(ShapeError::DegreeBits(_)))
    ));
    // Tree header: K and the middle variant's presence.
    for h in [
        TowerHeader {
            num_shards: 0,
            ..header
        },
        TowerHeader {
            num_shards: 1,
            ..header
        },
        TowerHeader {
            middle: None,
            ..header
        },
    ] {
        assert!(
            matches!(derive(&h, input), Err(KeyError::Header(_))),
            "{h:?}"
        );
    }
}

/// A tree whose weighted heights reach p is refused before any circuit is built.
#[test]
fn trees_over_the_multiplicity_bound_are_refused() {
    let fx = Fixture::load(Hole7::K2);
    let header = fx.header();
    let w0 = fx.shape(0).multiplicity_weight();
    let wm = fx.shape(1).multiplicity_weight();
    let max = usize::try_from(max_shards(w0, wm).unwrap()).unwrap();
    let input = formula_input_degree_bits(&fx.input);
    let t = Instant::now();
    let refused = KeyTower::derive(
        &TowerHeader {
            num_shards: max + 1,
            ..header
        },
        input,
        &layer(),
        Retain::KeysOnly,
    );
    assert!(
        matches!(
            refused,
            Err(KeyError::Node(NodeError::MultiplicityBound { .. }))
        ),
        "K = {}",
        max + 1
    );
    // Refused from the header alone (the shapes), not after building O(log K) circuits.
    assert!(t.elapsed().as_secs() < 60, "{:?}", t.elapsed());
}

/// K = 1: the root over shard 0's leaf alone, and a tower whose T_input height is not the
/// formula's has another root key.
#[test]
fn single_shard_tower_and_formula_height_binding() {
    let fx = Fixture::load(Hole7::K2);
    let header = TowerHeader {
        num_shards: 1,
        shard0: fx.header().shard0,
        middle: None,
    };
    let input = formula_input_degree_bits(&fx.input);
    let layer = layer();
    let tower = KeyTower::derive(&header, input, &layer, Retain::KeysOnly).unwrap();
    assert!(tower.nodes().is_empty());
    assert!(tower.root_key().is_root());
    assert_eq!(tower.root_key().label(), "R(L0)");
    let taller = KeyTower::derive(&header, input + 1, &layer, Retain::KeysOnly).unwrap();
    assert!(!taller.root_key().same_key(tower.root_key()));
    assert!(!taller.leaf(0).key.same_key(&tower.leaf(0).key));
}

// ---------------------------------------------------------------------------------------------
// The tower against the proof-referenced path (proves a whole tree)

/// Prove `fx`'s tree with the tower's circuits; rebuild every key on the proof-referenced path
/// from those proofs; check that the keys, the layer proof shapes and the wrap key agree, and
/// that the root proof verifies against the derived root key.
fn check_tower(fixture: Hole7) {
    let fx = Fixture::load(fixture);
    let k = fx.k();
    let layer = layer();
    let inner = D3Config::lrup_inner();
    let header = fx.header();
    let input = formula_input_degree_bits(&fx.input);
    let tower = KeyTower::derive(&header, input, &layer, Retain::Circuits).unwrap();
    let variant = |i: usize| usize::from(i != 0);
    assert_eq!(
        tower.nodes().len() + 1,
        Tree::rfc6962(k).unwrap().node_kinds(&variant).len(),
        "{fixture:?}: one node circuit per subtree class"
    );

    // Leaves, with the tower's leaf circuits; keep each variant's first proof.
    let mut leaves: Vec<Subtree> = Vec::with_capacity(k);
    let mut first_leaf: HashMap<bool, ProvedSubtree> = HashMap::new();
    for i in 0..k {
        let v = tower.leaf(i);
        let circuit = v.circuit.as_ref().unwrap();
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
        let traces = circuit
            .run(&LeafWitness {
                proof: &proof,
                spec: fx.spec(i),
                shared: (fx.native.alpha, fx.native.beta),
                preprocessed_commitment: &common.preprocessed.as_ref().unwrap().commitment,
                query_paths: &paths,
            })
            .unwrap();
        let statement = fx.expected(i).to_statement();
        let proved = ProvedSubtree::new(
            prove_layer_with_statement(&layer, &circuit.circuit, &traces, &statement).unwrap(),
            statement,
        );
        // The proving owner's verifier is the derived key's.
        v.key
            .verifier()
            .verify(&proved.subtree.proof, &proved.subtree.statement)
            .unwrap();
        leaves.push(proved.subtree.clone());
        first_leaf.entry(i == 0).or_insert(proved);
    }

    // Nodes and root, with the tower's node circuits (each run checks its children natively
    // against the shape-derived slot keys and contracts); keep each class's first proof.
    let mut first_node: HashMap<(bool, usize), ProvedSubtree> = HashMap::new();
    let tree = Tree::rfc6962(k).unwrap();
    let root_subtree = tree.fold(&mut |i| leaves[i].clone(), &mut |t, l, r| {
        let class = if t.len() == k {
            tower.root()
        } else {
            tower.node(t.start(), t.len()).unwrap()
        };
        let proved = class
            .circuit
            .as_ref()
            .unwrap()
            .prove(&layer, &[&l, &r])
            .unwrap();
        let subtree = proved.subtree.clone();
        first_node
            .entry((t.start() == 0, t.len()))
            .or_insert(proved);
        subtree
    });

    // The tree proved with the derived keys verifies against the derived root key, with
    // exactly the root's public values.
    let expected_root = RootOutputs {
        formula_root: fx.expected(0).preprocessed_root,
        n: u32::try_from(fx.input.clauses.len()).unwrap(),
        num_shards: u32::try_from(k).unwrap(),
    };
    assert_eq!(root_subtree.statement, expected_root.to_statement());
    tower
        .root_key()
        .verifier()
        .verify(&root_subtree.proof, &expected_root.to_statement())
        .unwrap();

    // The proof-referenced path, from those proofs: leaf variants...
    let leaf_key = |i: usize| -> ChildKey {
        let shape = fx.shape(i);
        assert_eq!(shape, tower.leaf(i).shape, "{fixture:?} leaf {i}: shape");
        let circuit = LeafCircuit::build(&inner, &shape).unwrap();
        let verifier = layer_verifier(&layer, &circuit.circuit).unwrap();
        let p = &first_leaf[&(i == 0)];
        ChildKey::leaf(
            &shape,
            verifier,
            Arc::clone(&p.subtree.proof),
            p.subtree.statement.clone(),
        )
    };
    let mut old_leaves = vec![leaf_key(0)];
    if k > 1 {
        old_leaves.push(leaf_key(1));
    }
    for (i, old) in old_leaves.iter().enumerate() {
        let derived = &tower.leaf(i).key;
        assert_same_key(&format!("{fixture:?} {}", old.label()), derived, old);
        assert_layer_shape(
            old.label(),
            derived.verifier(),
            &first_leaf[&(i == 0)].subtree.proof,
        );
    }
    // ...then every node class and the root, each built over proof-referenced child keys (the
    // trusted path verifies each reference natively first) and keyed by one of its proofs.
    let mut old_nodes: HashMap<(bool, usize), ChildKey> = HashMap::new();
    let old_root = tree.fold(
        &mut |i| old_leaves[usize::from(i != 0)].clone(),
        &mut |t, l, r| {
            let class = (t.start() == 0, t.len());
            if let Some(key) = old_nodes.get(&class) {
                return key.clone();
            }
            let role = if t.len() == k {
                NodeRole::Root
            } else {
                NodeRole::Inner
            };
            let circuit = NodeCircuit::build(&[&l, &r], role).unwrap();
            let p = &first_node[&class];
            let proved = ProvedSubtree {
                subtree: p.subtree.clone(),
                verifier: layer_verifier(&layer, &circuit.circuit).unwrap(),
                prepare: p.prepare,
                prove: p.prove,
                verify: p.verify,
            };
            let key = circuit.key(&proved);
            let derived = if role == NodeRole::Root {
                tower.root_key()
            } else {
                &tower.node(t.start(), t.len()).unwrap().key
            };
            assert_same_key(&format!("{fixture:?} {}", circuit.label()), derived, &key);
            assert_layer_shape(&circuit.label(), derived.verifier(), &p.subtree.proof);
            old_nodes.insert(class, key.clone());
            key
        },
    );
    assert!(old_root.is_root());

    // The wrap key from the derived root equals the one from the proved root.
    let config = OuterZkConfig::PRODUCTION;
    assert_eq!(
        tower.wrap_verifier(&config).unwrap(),
        WrapVerifier::recompute(&old_root, &config).unwrap(),
        "{fixture:?}: wrap key"
    );
}

#[test]
fn tower_matches_proof_derived_keys_k2() {
    check_tower(Hole7::K2);
}

#[test]
fn tower_matches_proof_derived_keys_k5() {
    check_tower(Hole7::K5);
}
