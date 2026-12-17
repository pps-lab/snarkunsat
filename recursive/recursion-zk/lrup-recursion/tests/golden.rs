//! The native verifier reproduces the checked-in golden transcript vectors
//! (`fixtures/golden/*.golden`) bit for bit. See `src/golden.rs` for how they are recorded and
//! the file format.
//!
//! Each golden file is tied to its fixture's bytes (length and Poseidon2 digest). The fixtures
//! are not byte-reproducible, so after `fixtures/generate.sh` the vectors must be regenerated:
//!
//! ```sh
//! cargo test --locked --release --test golden -- --ignored regenerate
//! ```
//!
//! Regenerate only for a new fixture, or for a transcript change that the pinned-version diff
//! explains; otherwise a mismatch is a transcript regression.

use lrup_recursion::config::{D3Config, FriParams, inner_common, inner_proof};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::golden::{Golden, GoldenFile, GoldenKind, fixture_digest, record};
use lrup_recursion::statement::MonoStatement;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_lookup::logup::LogUpGadget;
use p3_recursion::generate_batch_challenges;

fn content_lines(text: &str) -> Vec<&str> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect()
}

fn read_golden(fixture: Hole7) -> String {
    let path = Golden::path(fixture);
    std::fs::read_to_string(&path).unwrap_or_else(|e| {
        panic!(
            "{}: {e}. Generate it with `cargo test --locked --release --test golden -- \
             --ignored regenerate`",
            path.display()
        )
    })
}

/// Fail clearly when the fixture is not the one the vectors were recorded from.
fn check_fixture_binding(fixture: Hole7, golden: &GoldenFile) {
    let bytes = std::fs::read(fixture.path()).unwrap();
    let digest: Vec<u64> = fixture_digest(&bytes)
        .iter()
        .map(|v| v.as_canonical_u64())
        .collect();
    let recorded_len = golden.get("fixture_len").and_then(|v| v.first().copied());
    let recorded_digest = golden.get("fixture_digest");
    assert!(
        recorded_len == Some(bytes.len() as u64) && recorded_digest == Some(digest.as_slice()),
        "FIXTURE CHANGED: {} ({} bytes, digest {digest:?}) is not the certificate {} was \
         recorded from ({recorded_len:?} bytes, digest {recorded_digest:?}). The fixtures are \
         not byte-reproducible; after regenerating them, regenerate the golden vectors: \
         `cargo test --locked --release --test golden -- --ignored regenerate`",
        fixture.file_name(),
        bytes.len(),
        Golden::path(fixture).display(),
    );
}

#[test]
fn native_verifier_reproduces_golden_vectors() {
    for fixture in Hole7::ALL {
        let text = read_golden(fixture);
        let golden = GoldenFile::parse(&text).unwrap();
        check_fixture_binding(fixture, &golden);

        let replayed = record(fixture).unwrap_or_else(|e| panic!("{fixture:?}: {e}"));
        let rendered = replayed.to_text();
        let (want, got) = (content_lines(&text), content_lines(&rendered));
        for (i, (w, g)) in want.iter().zip(&got).enumerate() {
            assert_eq!(
                w, g,
                "{fixture:?}: TRANSCRIPT CHANGED at record {i} (golden first, replay second)"
            );
        }
        assert_eq!(want.len(), got.len(), "{fixture:?}: record count");
        eprintln!("{fixture:?}: {} records reproduced", want.len());
    }
}

/// The vectors are internally consistent: the shards' terminal sums cancel, `B` is the binding
/// tree over the recorded digests, and every query index is below its bound.
#[test]
fn golden_vectors_are_consistent() {
    use lrup_backend_p3::binding_tree::BindingHasher;
    for fixture in Hole7::ALL {
        let golden = GoldenFile::parse(&read_golden(fixture)).unwrap();
        check_fixture_binding(fixture, &golden);
        let replayed = record(fixture).unwrap();
        match &replayed.kind {
            GoldenKind::Mono(t) => {
                assert!(t.lookup_pair.is_some());
                assert!(t.query_indices.iter().all(|&i| i < 1 << t.index_bits));
            }
            GoldenKind::Sharded {
                bindings_root,
                shards,
                ..
            } => {
                assert_eq!(shards.len(), fixture.num_shards());
                let digests: Vec<_> = shards.iter().map(|s| s.binding_digest).collect();
                assert_eq!(
                    BindingHasher::new().root(&digests).as_ref(),
                    Some(bindings_root)
                );
                let total: lrup_backend_p3::Challenge = shards.iter().map(|s| s.terminal_sum).sum();
                assert_eq!(total, lrup_backend_p3::Challenge::ZERO);
                for s in shards {
                    assert!(s.transcript.lookup_pair.is_none());
                    assert_eq!(s.transcript.query_pow_bits, 22);
                    assert_eq!(
                        s.transcript.query_indices.len(),
                        FriParams::LRUP_INNER.num_queries
                    );
                }
            }
        }
    }
}

/// An independent replay of the monolithic transcript (Plonky3-recursion's witness
/// generation, `generate_batch_challenges`, which the in-circuit verifier mirrors) draws the
/// same challenges as the logged native verifier.
#[test]
fn mono_vectors_match_recursion_challenge_generation() {
    let Golden { kind, .. } = record(Hole7::Mono).unwrap();
    let GoldenKind::Mono(t) = kind else {
        panic!("mono")
    };
    let cert = Hole7::Mono.load().unwrap().into_mono().unwrap();
    let st = MonoStatement::new(&hole7_input(cert.id_end).unwrap());
    let common = inner_common(st.common(&cert.batch_proof.degree_bits));
    let proof = inner_proof(cert.batch_proof);
    let p = FriParams::LRUP_INNER;
    let extra = [
        p.log_blowup,
        p.log_final_poly_len,
        p.max_log_arity,
        p.commit_pow_bits,
        p.query_pow_bits,
        p.batch_pow_bits,
    ];
    let c = generate_batch_challenges(
        &st.airs,
        &D3Config::lrup_inner(),
        &proof,
        &st.public_values,
        Some(&extra),
        &common,
        &LogUpGadget,
    )
    .unwrap();
    let (alpha, beta) = t.lookup_pair.unwrap();
    let rounds = t.fri_betas.len();
    assert_eq!(c.len(), 5 + 2 * rounds + 1 + t.query_indices.len());
    assert_eq!([c[0], c[1]], [alpha, beta], "lookup pair");
    assert_eq!(c[2], t.constraint_challenge, "constraint challenge");
    assert_eq!(c[3], t.zeta, "zeta");
    assert_eq!(c[4], t.fri_alpha, "FRI batching challenge");
    for (i, beta) in t.fri_betas.iter().enumerate() {
        assert_eq!(&c[6 + 2 * i], beta, "FRI beta {i}");
    }
    let indices = &c[5 + 2 * rounds + 1..];
    for (i, (&want, got)) in t.query_indices.iter().zip(indices).enumerate() {
        assert_eq!(
            lrup_backend_p3::Challenge::from_usize(want),
            *got,
            "query {i}"
        );
    }
}

#[test]
#[ignore = "writes fixtures/golden/*.golden; run only after regenerating the fixtures"]
fn regenerate() {
    for fixture in Hole7::ALL {
        let golden = record(fixture).unwrap_or_else(|e| panic!("{fixture:?}: {e}"));
        let path = Golden::path(fixture);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, golden.to_text()).unwrap();
        eprintln!("wrote {}", path.display());
    }
}

/// The fixture binding notices any change: one flipped bit anywhere, or one byte more.
#[test]
fn fixture_digest_detects_changes() {
    let bytes = std::fs::read(Hole7::K2.path()).unwrap();
    let digest = fixture_digest(&bytes);
    for at in [0, 7, bytes.len() / 2, bytes.len() - 1] {
        let mut changed = bytes.clone();
        changed[at] ^= 1;
        assert_ne!(fixture_digest(&changed), digest, "bit flip at {at}");
    }
    let mut longer = bytes.clone();
    longer.push(0);
    assert_ne!(fixture_digest(&longer), digest, "trailing zero byte");
}
