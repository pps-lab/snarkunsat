//! The tree-shaped cross-shard transcript: binding digests, their
//! RFC 6962 Merkle root `B`, and `(alpha, beta)` from `"SHRD" | K | B`.
//!
//! Proves a synthetic 8-line refutation as K = 1, 2, 3 and 5 shards (3 and 5
//! give unbalanced trees), checks the verifier's intermediate values against
//! the prover's Phase-A values and against an independent recomputation of
//! the sponge, the compression and the tree, and checks that reordered,
//! dropped and duplicated shards, a tampered binding, a wrong K and a wrong
//! grinding witness are all rejected.
//!
//! `with_shard_count` is process-global: tests take `serial()`.

mod common;

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Mutex, MutexGuard};

use p3_batch_stark::{BatchTranscriptFailure, BatchVerificationError};
use p3_field::PrimeCharacteristicRing;
use p3_symmetric::Permutation;

use lrup_backend_p3::test_hooks::with_shard_count;
use lrup_backend_p3::{
    Digest, ProveVerifyError, ShardLayout, ShardedCertificate, ShardedProver, ShardedVerification,
    Val, VerifyError, poseidon_perm, verify_sharded, verify_sharded_parts,
};
use lrup_core::{Proof, parse_dimacs, parse_lrup};

static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

/// 8 derived lines, ids 10..=17.
fn chain() -> (Proof, String) {
    let (lrup, cnf) = common::chain(8);
    (parse_lrup(&lrup), cnf)
}

fn clauses(proof: &Proof) -> Vec<Vec<i32>> {
    proof.inputs.iter().map(|c| c.lits.clone()).collect()
}

const SPLITS: [&[u32]; 4] = [&[17], &[13, 17], &[11, 14, 17], &[11, 12, 13, 15, 17]];
const K5: &[u32] = &[11, 12, 13, 15, 17];

fn verify(cert: &ShardedCertificate) -> Result<ShardedVerification, ProveVerifyError> {
    verify_sharded_parts(&clauses(&chain().0), 1, cert)
}

fn reparse(cert: &ShardedCertificate) -> ShardedCertificate {
    ShardedCertificate::from_bytes(&cert.to_bytes()).expect("certificate round-trip failed")
}

fn prove(id_ends: &[u32]) -> ShardedCertificate {
    let (proof, _) = chain();
    let prover = ShardedProver::commit(&proof, &ShardLayout::pow2(id_ends.to_vec())).unwrap();
    reparse(&prover.certificate().unwrap())
}

fn expect_reject(name: &str, run: impl FnOnce() -> Result<ShardedVerification, ProveVerifyError>) {
    let outcome = catch_unwind(AssertUnwindSafe(run));
    match outcome {
        Ok(Err(_)) => {}
        Ok(Ok(_)) => panic!("{name}: ACCEPTED"),
        Err(_) => panic!("{name}: the verifier panicked instead of rejecting"),
    }
}

// ---- an independent model of H and the tree --------------------------------

/// Poseidon2 W12 padding-free sponge, rate 6, overwrite mode, 6-element output.
fn sponge(input: &[Val]) -> Digest {
    let perm = poseidon_perm();
    let mut state = [Val::ZERO; 12];
    for block in input.chunks(6) {
        state[..block.len()].copy_from_slice(block);
        perm.permute_mut(&mut state);
    }
    core::array::from_fn(|i| state[i])
}

/// Truncated Poseidon2 W12 on `left | right`.
fn compress(left: Digest, right: Digest) -> Digest {
    let mut state = [Val::ZERO; 12];
    state[..6].copy_from_slice(&left);
    state[6..].copy_from_slice(&right);
    poseidon_perm().permute_mut(&mut state);
    core::array::from_fn(|i| state[i])
}

/// The RFC 6962 trees for the K tested, written out by hand.
fn explicit_root(d: &[Digest]) -> Digest {
    let c = compress;
    match d.len() {
        1 => d[0],
        2 => c(d[0], d[1]),
        3 => c(c(d[0], d[1]), d[2]),
        5 => c(c(c(d[0], d[1]), c(d[2], d[3])), d[4]),
        k => panic!("no explicit tree for K = {k}"),
    }
}

// ---- K = 1, 2, 3, 5 --------------------------------------------------------

#[test]
fn tree_transcript_round_trips_for_k_1_2_3_5() {
    let _g = serial();
    let (proof, cnf) = chain();
    for id_ends in SPLITS {
        let k = id_ends.len();
        let prover = ShardedProver::commit(&proof, &ShardLayout::pow2(id_ends.to_vec())).unwrap();
        let setup = prover.setup();
        let cert = reparse(&prover.certificate().unwrap());
        assert_eq!(cert.shards.len(), k);

        // The CLI path: verify from the DIMACS formula.
        let v = verify_sharded(&parse_dimacs(&cnf, 17), &cert)
            .unwrap_or_else(|e| panic!("K = {k}: {e}"));

        // Verifier and prover agree on every intermediate value.
        let digests: Vec<Digest> = v.shards.iter().map(|s| s.binding_digest).collect();
        assert_eq!(digests, setup.binding_digests, "K = {k}: binding digests");
        assert_eq!(v.bindings_root, setup.bindings_root, "K = {k}: B");
        assert_eq!((v.alpha, v.beta), (setup.alpha(), setup.beta()), "K = {k}: pair");
        assert_eq!(cert.lookup_pow_witness, Val::ZERO, "zero-bit grind");

        // The digests are the sponge over the prover's bindings' encodings.
        for (i, binding) in setup.bindings.iter().enumerate() {
            let enc = binding.to_field_elements(|cap| cap.roots().iter().flatten().copied().collect());
            assert_eq!(sponge(&enc), digests[i], "K = {k}: digest {i}");
        }
        // And B is the hand-written tree over them.
        assert_eq!(v.bindings_root, explicit_root(&digests), "K = {k}: root");

        // The terminals cancel across shards (and only across them, K > 1).
        let total: lrup_backend_p3::Challenge = v.shards.iter().map(|s| s.terminal_sum).sum();
        assert_eq!(total, lrup_backend_p3::Challenge::ZERO);
        if k > 1 {
            assert_ne!(v.shards[0].terminal_sum, lrup_backend_p3::Challenge::ZERO);
        }
        // Shards carry their spec.
        assert!(v.shards[0].spec.with_input && v.shards[k - 1].spec.is_final);
    }
}

/// Phase B on demand: shard i proved alone (out of order, twice) matches the
/// in-order proof up to the query-phase grind (whose witness a parallel
/// search picks nondeterministically), and a certificate assembled from
/// on-demand proofs verifies.
#[test]
fn shards_prove_on_demand() {
    let _g = serial();
    let (proof, _) = chain();
    let prover = ShardedProver::commit(&proof, &ShardLayout::pow2(K5.to_vec())).unwrap();
    let in_order = prover.certificate().unwrap();
    let ser = |x: &dyn erased::Ser| x.bytes();
    for i in [3, 0, 4, 3] {
        let alone = prover.prove_shard(i).unwrap();
        let (a, b) = (&alone.batch_proof, &in_order.shards[i].batch_proof);
        assert_eq!(ser(&a.commitments), ser(&b.commitments), "shard {i} commitments");
        assert_eq!(ser(&a.opened_values), ser(&b.opened_values), "shard {i} openings");
        assert_eq!(ser(&a.lookup_terminals), ser(&b.lookup_terminals), "shard {i} terminals");
        assert_eq!(a.degree_bits, b.degree_bits, "shard {i} degree bits");
        assert_eq!(alone.id_end, in_order.shards[i].id_end);
    }
    let mut shards: Vec<_> = (0..5).rev().map(|i| prover.prove_shard(i).unwrap()).collect();
    shards.reverse();
    let cert = ShardedCertificate { shards, lookup_pow_witness: prover.lookup_pow_witness() };
    verify(&reparse(&cert)).expect("on-demand shards verify");
    assert!(prover.prove_shard(5).is_err(), "no shard 5");
}

mod erased {
    pub trait Ser {
        fn bytes(&self) -> Vec<u8>;
    }
    impl<T: serde::Serialize> Ser for T {
        fn bytes(&self) -> Vec<u8> {
            bincode::serialize(self).unwrap()
        }
    }
}

// ---- rejections ------------------------------------------------------------

#[test]
fn reordered_shards_rejected() {
    let _g = serial();
    let mut cert = prove(K5);
    cert.shards.swap(1, 2);
    expect_reject("swapped middle shards", || verify(&cert));
    cert.shards.swap(1, 2);
    cert.shards.swap(0, 4);
    expect_reject("swapped first and last", || verify(&cert));
}

#[test]
fn dropped_shard_rejected() {
    let _g = serial();
    for i in 0..K5.len() {
        let mut cert = prove(K5);
        cert.shards.remove(i);
        expect_reject(&format!("shard {i} dropped"), || verify(&cert));
    }
}

#[test]
fn duplicated_shard_rejected() {
    let _g = serial();
    for i in 0..K5.len() {
        let mut cert = prove(K5);
        let dup = reparse(&cert).shards.swap_remove(i);
        cert.shards.insert(i, dup);
        expect_reject(&format!("shard {i} duplicated"), || verify(&cert));
    }
}

/// A shard binding changed after the fact: one element of shard 2's main
/// root. It moves `B` and so the pair, and fails that shard's openings.
#[test]
fn tampered_binding_rejected() {
    let _g = serial();
    let mut cert = prove(K5);
    let main = &mut cert.shards[2].batch_proof.commitments.main;
    let mut roots = main.roots().to_vec();
    roots[0][3] += Val::ONE;
    *main = p3_symmetric::MerkleCap::new(roots);
    expect_reject("tampered main root", || verify(&cert));
}

/// The verifier absorbing a different K than the prover drew the pair with:
/// every shard is then checked under the wrong pair.
#[test]
fn wrong_shard_count_rejected() {
    let _g = serial();
    let cert = prove(K5);
    with_shard_count(5, || verify(&cert)).expect("same K through the hook verifies");
    for k in [1, 4, 6, 8] {
        expect_reject(&format!("K = {k}"), || with_shard_count(k, || verify(&cert)));
    }
}

/// The cross-shard grind is configured at 0 bits, so its witness must be 0.
#[test]
fn wrong_pow_witness_rejected() {
    let _g = serial();
    let mut cert = prove(&[13, 17]);
    for w in [Val::ONE, -Val::ONE] {
        cert.lookup_pow_witness = w;
        match verify(&cert) {
            Err(VerifyError::Batch(BatchVerificationError::Transcript(
                BatchTranscriptFailure::NonCanonicalSharedLookupPowWitness,
            ))) => {}
            other => panic!("witness {w}: expected NonCanonicalSharedLookupPowWitness, got {other:?}"),
        }
    }
}

/// Certificates of different splits do not mix: the 3-shard and the 5-shard
/// split both end with a shard proving 16..=17, so splicing one into the
/// other keeps every id consistent, but the shard was proved under the other
/// split's pair.
#[test]
fn shard_from_other_split_rejected() {
    let _g = serial();
    let a = prove(&[11, 15, 17]);
    let mut b = prove(K5);
    b.shards[4] = reparse(&a).shards.swap_remove(2);
    expect_reject("final shard from the 3-shard split", || verify(&b));
}
