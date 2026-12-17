//! The private-formula `--zk` mode: the formula is hidden behind a salted commitment.
//!
//! - `commitment_hash_circuit_matches_native` (no proving; circuits executed only): the wrap's
//!   in-circuit formula commitment equals the native mirror for random roots, `n` and OS salts,
//!   and a wrong digest fails execution.
//! - `snark_and_zk_towers_differ` (proof-free key towers, ~2 GB): for one header, the private
//!   tower's shard-0 leaf, root and wrap keys differ from the public tower's (also at equal
//!   T_input degree bits), its middle leaf key is the public one.
//! - `private_keys_match_legacy_derivation` (proof-free, ~4 K = 2 towers): the private-mode
//!   shard-0 leaf key, root key and wrap key derived without materialising any table of T_input's
//!   height (the fork's `CommonData::from_airs_and_degrees_committed` with a dummy commitment)
//!   equal those of the reference derivation that commits the all-zero skeleton
//!   (`leaf::with_legacy_private_common`), at T_input 2^9 and 2^12; towers for different heights
//!   differ.
//! - `private_keys_at_huge_input_heights` (proof-free): the full private tower and wrap key for
//!   a header declaring T_input 2^30 and 2^31 (the domain bound) derive in time and memory
//!   independent of that height; 2^32 and a 255-bit field are refused before any circuit.
//! - `private_shard0_leaf_binds_n` (proves shard 0 of hole7 in private mode, builds and runs
//!   leaf circuits, no layer proof): the private shard-0 leaf accepts the honest shard and outputs
//!   `id_start = n + 1` and lrup's private formula commitment as its preprocessed root; with
//!   `id_start` shifted (so `n = id_start − 1` is not the proof's `n`) it is rejected; the public
//!   shard-0 leaf refuses the private proof (shape) and, packed anyway, rejects it at execution.
//!   (No valid private shard proof with `n ≠ id_start − 1` exists to feed it: lrup's prover
//!   cannot produce one, and building one needs lrup's private trace code. The circuit has no
//!   input for `n` at all: it is the ALU difference `id_start − 1`.)
//! - `k2_zk_end_to_end_without_cnf` (the whole `--zk` pipeline at K = 2, ~8 GiB peak for the
//!   wrap): the ZK file carries no formula root and no `n`; it verifies with no CNF; a CNF
//!   verifier refuses it; `check_formula` accepts the right CNF with the opening and refuses
//!   another CNF (a changed literal, swapped or removed clauses, one too large for the header's
//!   T_input), another salt, another `n`; a changed commitment, `K`, T_input degree bits or line
//!   degree bits in the file is refused; the file relabelled as the version-1 ZK layout is
//!   refused.
//!
//! Run in release, alone, one test at a time:
//!
//! ```sh
//! cargo test --locked --release --test private_formula -- --test-threads=1 --nocapture
//! ```

use std::sync::OnceLock;

use lrup_backend_p3::{PrivateShardedProver, ShardLayout};
use lrup_core::{Proof, VerifierInput};
use lrup_recursion::budget::{self, Sizing};
use lrup_recursion::config::{D3Config, DIGEST, EF, F, FriParams, inner_common, inner_proof};
use lrup_recursion::fixtures::hole7_input;
use lrup_recursion::formula::{
    FormulaError, FormulaOpening, SALT_LEN, check_formula, formula_commitment,
    formula_commitment_circuit, fresh_salt, opening_path,
};
use lrup_recursion::keys::{
    KeyTower, LineDegreeBits, Retain, TowerHeader, formula_input_degree_bits,
    private_input_degree_bits,
};
use lrup_recursion::keys::{KeyError, MAX_INPUT_DEGREE_BITS, ZkHeader};
use lrup_recursion::leaf::{
    LeafCircuit, LeafOutputs, LeafShape, LeafWitness, statement_values, with_legacy_private_common,
};
use lrup_recursion::outer_zk::OuterZkConfig;
use lrup_recursion::pipeline::{self, MiMalloc, ProveOptions, ShardCaps};
use lrup_recursion::proof_file::{FormatError, ProofFile, ZK_PREFIX_LEN, decode};
use lrup_recursion::shard::shard_query_paths;
use lrup_recursion::verify::{VerifyError, VerifyParams, ZkKeys, verify_with, verify_zk_with};
use lrup_recursion::{FormulaMode, OutputMode};
use p3_circuit::CircuitBuilder;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_recursion::{FriRecursionConfig, Target};

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

fn hole7() -> &'static Proof {
    static PROOF: OnceLock<Proof> = OnceLock::new();
    PROOF.get_or_init(|| {
        let text =
            std::fs::read_to_string(lrup_recursion::fixtures::dir().join("hole7.lrup")).unwrap();
        lrup_core::parse_lrup(&text)
    })
}

fn cnf() -> VerifierInput {
    hole7_input(hole7().lrup_lines.last().unwrap().id).unwrap()
}

/// Explicit caps (log2 T_derived, T_hint, T_conflict) under which the planner cuts hole7 into
/// exactly two shards, ids `205..=4742` and `4743..=6729` (the K = 2 fixture's cut), in both
/// modes (the cut does not depend on the formula mode). Checked with the planner.
/// Not the fixture's own shard heights: that certificate was budget-planned (`--mem-budget 2G`,
/// each shard padded to its own powers of two), and its shard 1 heights (2^14, 2^17, 2^14) as
/// caps cut hole7 into 4.
const CAPS_K2: (u32, u32, u32) = (16, 18, 15);

fn k2_caps() -> ShardCaps {
    let (d, h, c) = CAPS_K2;
    ShardCaps::from_log2(d, h, c)
}

fn k2_layout() -> ShardLayout {
    let sizing = Sizing {
        budget: None,
        caps: Some(k2_caps()),
    };
    let plan = budget::plan_for(hole7(), &sizing, OutputMode::Zk, None, 0).unwrap();
    assert_eq!(plan.num_shards(), 2, "CAPS_K2 cut hole7 in two");
    ShardLayout::from_cap_plan(&plan.plan)
}

fn layer() -> D3Config {
    D3Config::recursion_layer(FriParams::recursion_from_env()).unwrap()
}

/// The in-circuit commitment (as the wrap computes it from the verified root targets and the
/// salt's private inputs) equals the native mirror; a wrong digest fails execution.
#[test]
fn commitment_hash_circuit_matches_native() {
    for trial in 0..4usize {
        let root: [F; DIGEST] = core::array::from_fn(|i| {
            F::from_u64(0x9E37_79B9_7F4A_7C15u64.wrapping_mul((trial * DIGEST + i + 1) as u64))
        });
        let n = 1000 + trial as u32;
        let salt = fresh_salt().unwrap();
        let expected = formula_commitment(&root, n, &salt);
        for wrong in [false, true] {
            let mut b = CircuitBuilder::<EF>::new();
            D3Config::lrup_inner()
                .prepare_circuit_for_verification(&mut b)
                .unwrap();
            let root_t: Vec<Target> = (0..DIGEST).map(|_| b.public_input()).collect();
            let n_t = b.public_input();
            let salt_t = b.alloc_private_inputs(SALT_LEN, "salt");
            let digest = formula_commitment_circuit(&mut b, &root_t, n_t, &salt_t).unwrap();
            for (j, (&t, &v)) in digest.iter().zip(&expected).enumerate() {
                let v = if wrong && j == trial % DIGEST {
                    v + F::ONE
                } else {
                    v
                };
                let c = b.define_const(EF::from(v));
                let d = b.sub(t, c);
                b.assert_zero(d);
            }
            let circuit = b.build().unwrap();
            let mut runner = circuit.runner();
            let mut public: Vec<EF> = root.iter().map(|&v| EF::from(v)).collect();
            public.push(EF::from(F::from_u32(n)));
            runner.set_public_inputs(&public).unwrap();
            let private: Vec<EF> = salt.iter().map(|&v| EF::from(v)).collect();
            runner.set_private_inputs(&private).unwrap();
            assert_eq!(runner.run().is_ok(), !wrong, "trial {trial}, wrong {wrong}");
        }
    }
}

/// One header, two formula modes: different shard-0 leaves, so different roots and wraps; the
/// middle leaf is shared.
#[test]
fn snark_and_zk_towers_differ() {
    let caps = k2_caps();
    let bits = |c: u64| c.trailing_zeros() as usize;
    let line = LineDegreeBits {
        derived: bits(caps.derived),
        hint: bits(caps.hint),
        conflict: bits(caps.conflict),
    };
    let header = TowerHeader {
        num_shards: 2,
        shard0: line,
        middle: Some(line),
    };
    let cnf = cnf();
    let layer = layer();
    let public_bits = formula_input_degree_bits(&cnf);
    let private_bits = private_input_degree_bits(&cnf.clauses, None).unwrap();
    let public = KeyTower::derive(&header, public_bits, &layer, Retain::KeysOnly).unwrap();
    let derive = |bits| {
        KeyTower::derive_in(FormulaMode::Private, &header, bits, &layer, Retain::KeysOnly)
            .unwrap()
    };
    for private in [derive(private_bits), derive(public_bits)] {
        assert_eq!(private.formula(), FormulaMode::Private);
        assert!(!private.leaf(0).key.same_key(&public.leaf(0).key));
        assert!(private.leaf(1).key.same_key(&public.leaf(1).key));
        assert!(!private.root_key().same_key(public.root_key()));
        assert_ne!(private.root_key().preprocessed_root(), public.root_key().preprocessed_root());
        let config = OuterZkConfig::PRODUCTION;
        assert_ne!(
            private.wrap_verifier(&config).unwrap(),
            public.wrap_verifier(&config).unwrap()
        );
    }
    eprintln!("T_input degree bits: public {public_bits}, private {private_bits}");
}

/// The K = 2 tree header at [`CAPS_K2`] (both variants padded to the caps).
fn k2_header() -> TowerHeader {
    let (d, h, c) = CAPS_K2;
    let line = LineDegreeBits {
        derived: d as usize,
        hint: h as usize,
        conflict: c as usize,
    };
    TowerHeader {
        num_shards: 2,
        shard0: line,
        middle: Some(line),
    }
}

fn hex(root: Option<[F; DIGEST]>) -> String {
    root.map_or("none".into(), |r| {
        r.iter()
            .map(|e| format!("{:016x}", e.as_canonical_u64()))
            .collect::<Vec<_>>()
            .join(":")
    })
}

/// The private shard-0 derivation (no table of T_input's height) gives byte-identical keys
/// to the reference one (the all-zero skeleton and T_range committed), at two T_input heights.
#[test]
fn private_keys_match_legacy_derivation() {
    let header = k2_header();
    let layer = layer();
    let config = OuterZkConfig::PRODUCTION;
    let derive = |bits: usize| {
        KeyTower::derive_in(FormulaMode::Private, &header, bits, &layer, Retain::KeysOnly).unwrap()
    };
    let mut roots = Vec::new();
    for bits in [9, 12] {
        let t = std::time::Instant::now();
        let default = derive(bits);
        let default_time = t.elapsed();
        let t = std::time::Instant::now();
        let reference = with_legacy_private_common(|| derive(bits));
        let reference_time = t.elapsed();
        let (n0, o0) = (&default.leaf(0).key, &reference.leaf(0).key);
        eprintln!(
            "T_input 2^{bits}: shard-0 leaf key default {} reference {}",
            hex(n0.preprocessed_root()),
            hex(o0.preprocessed_root())
        );
        eprintln!(
            "T_input 2^{bits}: root key default {} reference {}",
            hex(default.root_key().preprocessed_root()),
            hex(reference.root_key().preprocessed_root())
        );
        assert!(n0.same_key(o0), "shard-0 leaf keys differ at 2^{bits}");
        assert_eq!(n0.verifier().relation(), o0.verifier().relation());
        assert!(default.leaf(1).key.same_key(&reference.leaf(1).key));
        assert!(default.root_key().same_key(reference.root_key()), "root keys differ at 2^{bits}");
        let (nw, ow) = (default.wrap_verifier(&config).unwrap(), reference.wrap_verifier(&config).unwrap());
        eprintln!(
            "T_input 2^{bits}: wrap key default {} reference {}; derivation default {default_time:.2?}, reference \
             {reference_time:.2?}",
            hex(Some(nw.preprocessed_root())),
            hex(Some(ow.preprocessed_root()))
        );
        assert_eq!(nw, ow, "wrap keys differ at 2^{bits}");
        roots.push((default.root_key().clone(), nw));
    }
    // A proof made for one T_input height has other keys than a header declaring another.
    assert!(!roots[0].0.same_key(&roots[1].0));
    assert_ne!(roots[0].1, roots[1].1);
}

/// The full private tower and wrap key for a header declaring an enormous T_input: proof-free,
/// and independent of the height. Anything above the domain bound is
/// refused before any circuit is built.
#[test]
fn private_keys_at_huge_input_heights() {
    let header = k2_header();
    let layer = layer();
    let config = OuterZkConfig::PRODUCTION;
    let params = VerifyParams::from_env();
    assert_eq!(MAX_INPUT_DEGREE_BITS, 31);
    let mut wraps = Vec::new();
    for bits in [30, MAX_INPUT_DEGREE_BITS] {
        let t = std::time::Instant::now();
        let tower =
            KeyTower::derive_in(FormulaMode::Private, &header, bits, &layer, Retain::KeysOnly)
                .unwrap();
        let tower_time = t.elapsed();
        let wrap = tower.wrap_verifier(&config).unwrap();
        eprintln!(
            "T_input 2^{bits}: tower {tower_time:.2?}, + wrap key {:.2?} (root {})",
            t.elapsed() - tower_time,
            hex(tower.root_key().preprocessed_root())
        );
        wraps.push(wrap);
    }
    assert_ne!(wraps[0], wraps[1]);
    // Above the bound: refused at once, by the tower and by the ZK verifier's key derivation.
    for bits in [MAX_INPUT_DEGREE_BITS + 1, 255] {
        let t = std::time::Instant::now();
        let e = KeyTower::derive_in(FormulaMode::Private, &header, bits, &layer, Retain::KeysOnly)
            .err()
            .expect("refused");
        assert!(matches!(e, KeyError::Header(_)), "{e}");
        let zk = ZkHeader {
            tower: header,
            input_degree_bits: bits,
        };
        assert!(matches!(
            ZkKeys::derive(&zk, &params),
            Err(VerifyError::Keys(KeyError::Header(_)))
        ));
        assert!(t.elapsed() < std::time::Duration::from_secs(1), "refused before any circuit");
    }
}

/// Shard 0 of hole7 proved in private mode through its leaf circuit (no layer proof).
#[test]
fn private_shard0_leaf_binds_n() {
    let proof = hole7();
    let n = proof.inputs.len() as u32;
    let prover = PrivateShardedProver::commit(proof, &k2_layout(), None).unwrap();
    let setup = prover.setup();
    let spec = setup.specs[0];
    assert_eq!(spec.id_start, n + 1);
    let cert = prover.prove_shard(0).unwrap();
    let st = pipeline::private_shard_statement_for(proof, spec).unwrap();
    let common = inner_common(st.common(&cert.batch_proof.degree_bits));
    let commitment = common.preprocessed.as_ref().unwrap().commitment.clone();
    assert_eq!(&commitment, prover.formula_commitment());
    let bp = inner_proof(cert.batch_proof);
    let inner = D3Config::lrup_inner();
    let paths = shard_query_paths(&inner, &st.airs, &st.public_values, &bp, &common, &setup.shared)
        .unwrap();
    let witness = |spec| LeafWitness {
        proof: &bp,
        spec,
        shared: (setup.alpha(), setup.beta()),
        preprocessed_commitment: &commitment,
        query_paths: &paths,
    };

    let shape = LeafShape::from_degree_bits_in(FormulaMode::Private, true, &bp.degree_bits).unwrap();
    assert_eq!(shape.formula(), FormulaMode::Private);
    let circuit = LeafCircuit::build(&inner, &shape).unwrap();
    assert!(circuit.fixed_preprocessed().is_none(), "nothing pins the formula");
    let traces = circuit.run(&witness(spec)).unwrap();
    let out = LeafOutputs::from_statement(&statement_values(&traces).unwrap()).unwrap();
    assert_eq!(out.id_start, n + 1);
    assert!(out.with_input);
    assert_eq!(out.preprocessed_root, commitment.roots()[0]);

    // `n = id_start - 1` against a shard whose T_input says otherwise: rejected.
    for shifted in [spec.id_start - 1, spec.id_start + 1] {
        let mut s = spec;
        s.id_start = shifted;
        let e = circuit.run(&witness(s)).expect_err("a shifted id_start");
        eprintln!("id_start {shifted} (n = {}): {e}", shifted - 1);
    }

    // The public shard-0 leaf (other T_input, no `n`) refuses the private shard, by shape and,
    // packed anyway, at execution.
    let public_shape = LeafShape::from_degree_bits(true, &bp.degree_bits).unwrap();
    assert_ne!(public_shape, shape);
    let public_circuit = LeafCircuit::build(&inner, &public_shape).unwrap();
    assert!(public_circuit.run(&witness(spec)).is_err());
    let (public, private) = LeafCircuit::pack_unchecked(&witness(spec));
    assert!(
        public_circuit
            .run_packed(&public, &private, &paths)
            .is_err()
    );
}

/// The `--zk` pipeline at K = 2 and everything a holder of the file, or of the opening, can
/// check.
#[test]
fn k2_zk_end_to_end_without_cnf() {
    let cnf = cnf();
    let opts = ProveOptions::with_caps(OutputMode::Zk, k2_caps());
    let out = pipeline::prove(hole7(), &opts).unwrap();
    assert_eq!(out.header.num_shards, 2);
    let root = out.statement.clone();
    assert_eq!(root.n as usize, cnf.clauses.len());
    let (file, opening) = out.into_parts().unwrap();
    let opening = opening.expect("a --zk run returns its opening");
    assert_eq!(opening.n, root.n);
    let bytes = file.encode().unwrap();

    // The file: the ZK layout, re-encoding to itself; T_input's private degree bits in the
    // header; neither the formula root nor `n` anywhere in its prefix.
    let ProofFile::Zk {
        header, statement, ..
    } = decode(&bytes).unwrap()
    else {
        panic!("a --zk run writes a ZK file");
    };
    assert_eq!(decode(&bytes).unwrap().encode().unwrap(), bytes);
    assert_eq!(
        header.input_degree_bits,
        private_input_degree_bits(&cnf.clauses, None).unwrap()
    );
    assert_eq!(statement.formula_commitment, opening.commitment(&root.formula_root));
    let prefix = &bytes[..ZK_PREFIX_LEN];
    for e in root.formula_root {
        let le = e.as_canonical_u64().to_le_bytes();
        assert!(!prefix.windows(8).any(|w| w == le), "a formula root element in the file");
    }

    // Verified with no CNF; a CNF verifier refuses it.
    let params = VerifyParams::from_env();
    let v = verify_zk_with(&bytes, &params).unwrap();
    assert_eq!(v.statement, statement);
    assert_eq!(v.header, header);
    eprintln!(
        "K = 2 ZK: {} bytes; checks {:.2?}, keys {:.2?}, proof {:.2?}",
        bytes.len(),
        v.checks_time,
        v.keys_time,
        v.proof_time
    );
    for require_zk in [false, true] {
        assert!(matches!(
            verify_with(&cnf, &bytes, require_zk, &params),
            Err(VerifyError::ZkWithCnf)
        ));
    }

    // The opening: through its 0600 file, then against the CNF.
    let path = opening_path(&std::env::temp_dir().join(format!(
        "lrr-private-formula-{}.proof",
        std::process::id()
    )));
    opening.write(&path).unwrap();
    let read = FormulaOpening::read(&path).unwrap();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(read, opening);
    let check = check_formula(&cnf, &read, &bytes).unwrap();
    assert_eq!(check.n, cnf.clauses.len());
    assert_eq!(check.statement, statement);

    let with_clauses = |edit: &dyn Fn(&mut Vec<Vec<i32>>)| {
        let mut clauses = cnf.clauses.clone();
        edit(&mut clauses);
        VerifierInput {
            id_start: clauses.len() as u32 + 1,
            clauses,
            id_end: 0,
        }
    };
    let refused = |r: Result<_, FormulaError>, what: &str, ok: &dyn Fn(&FormulaError) -> bool| {
        match r {
            Err(e) if ok(&e) => eprintln!("{what}: {e}"),
            Err(e) => panic!("{what}: refused for the wrong reason: {e}"),
            Ok(_) => panic!("{what}: accepted"),
        }
    };
    let mismatch = |e: &FormulaError| matches!(e, FormulaError::Mismatch);
    refused(
        check_formula(&with_clauses(&|c| c[3][0] = -c[3][0]), &opening, &bytes),
        "a changed literal",
        &mismatch,
    );
    refused(
        check_formula(&with_clauses(&|c| c.swap(0, 1)), &opening, &bytes),
        "two clauses swapped",
        &mismatch,
    );
    refused(
        check_formula(&with_clauses(&|c| drop(c.pop())), &opening, &bytes),
        "a removed clause",
        &|e| matches!(e, FormulaError::ClauseCount { .. }),
    );
    let other_n = FormulaOpening {
        n: opening.n - 1,
        ..opening.clone()
    };
    refused(
        check_formula(&with_clauses(&|c| drop(c.pop())), &other_n, &bytes),
        "a removed clause with n following it",
        &mismatch,
    );
    let other_salt = FormulaOpening {
        salt: fresh_salt().unwrap(),
        ..opening.clone()
    };
    refused(check_formula(&cnf, &other_salt, &bytes), "another salt", &mismatch);
    let mut one_off = opening.clone();
    one_off.salt[SALT_LEN - 1] += F::ONE;
    refused(check_formula(&cnf, &one_off, &bytes), "a salt element changed", &mismatch);
    let mut too_many = cnf.clauses.clone();
    too_many.extend(std::iter::repeat_n(vec![1, 2, 3], 4 << header.input_degree_bits));
    let big = VerifierInput {
        id_start: too_many.len() as u32 + 1,
        clauses: too_many,
        id_end: 0,
    };
    let big_opening = FormulaOpening {
        n: big.clauses.len() as u32,
        ..opening.clone()
    };
    refused(
        check_formula(&big, &big_opening, &bytes),
        "a formula above the header's T_input height",
        &|e| matches!(e, FormulaError::InputHeight { .. }),
    );

    // The file edited (the proof unchanged): every public value and header field matters.
    let ProofFile::Zk {
        header, statement, proof,
    } = decode(&bytes).unwrap()
    else {
        unreachable!()
    };
    let reencode = |edit: &dyn Fn(&mut lrup_recursion::keys::ZkHeader, &mut lrup_recursion::formula::ZkStatement)| {
        let (mut h, mut s) = (header, statement.clone());
        edit(&mut h, &mut s);
        lrup_recursion::proof_file::encode_zk(&h, &s, &proof).unwrap()
    };
    let commitment = reencode(&|_, s| s.formula_commitment[0] += F::ONE);
    assert!(matches!(verify_zk_with(&commitment, &params), Err(VerifyError::Proof(_))));
    refused(check_formula(&cnf, &opening, &commitment), "a changed commitment", &mismatch);
    let k = reencode(&|_, s| s.num_shards = 3);
    assert!(matches!(
        verify_zk_with(&k, &params),
        Err(VerifyError::ShardCount { .. })
    ));
    let k3 = reencode(&|h, s| {
        h.tower.num_shards = 3;
        s.num_shards = 3;
    });
    assert!(verify_zk_with(&k3, &params).is_err());
    let input_bits = reencode(&|h, _| h.input_degree_bits += 1);
    assert!(verify_zk_with(&input_bits, &params).is_err());
    let line_bits = reencode(&|h, _| h.tower.shard0.derived += 1);
    assert!(verify_zk_with(&line_bits, &params).is_err());
    let keys = ZkKeys::derive(&header, &params).unwrap();
    assert_eq!(keys.verify(&bytes).unwrap().statement, statement);
    assert!(matches!(keys.verify(&input_bits), Err(VerifyError::KeysMismatch)));
    // The version-1 (public-formula) ZK layout is gone: this file relabelled as version 1.
    let mut v1 = bytes.clone();
    v1[8..10].copy_from_slice(&1u16.to_le_bytes());
    assert!(matches!(
        verify_zk_with(&v1, &params),
        Err(VerifyError::Format(FormatError::LegacyZk))
    ));
}
