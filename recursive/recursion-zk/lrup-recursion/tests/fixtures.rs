//! The hole7 fixtures load and verify natively through lrup's own verifier, and this
//! crate's monolithic statement and config newtype agree with it.

use lrup_backend_p3::{Challenge, ShardSpec, make_config, verify, verify_sharded_parts};
use lrup_recursion::config::{D3Config, FriParams, inner_common, inner_proof};
use lrup_recursion::fixtures::{Hole7, LoadedCertificate, hole7_input, load_certificate};
use lrup_recursion::mono::query_paths;
use lrup_recursion::statement::MonoStatement;
use p3_batch_stark::verify_batch;
use p3_field::PrimeCharacteristicRing;

/// hole7: 204 input clauses, derived ids 205..=6729 (fixtures/README.md).
const N_INPUTS: usize = 204;
const ID_START: u32 = 205;
const ID_END: u32 = 6729;

fn mono() -> lrup_backend_p3::Certificate {
    Hole7::Mono
        .load()
        .unwrap()
        .into_mono()
        .expect("hole7.mono.cert is monolithic")
}

#[test]
fn every_fixture_loads_with_its_kind() {
    for fixture in Hole7::ALL {
        let cert = fixture
            .load()
            .unwrap_or_else(|e| panic!("{fixture:?}: {e}"));
        assert_eq!(cert.id_end(), Some(ID_END), "{fixture:?}");
        match (fixture, cert) {
            (Hole7::Mono, LoadedCertificate::Mono(_)) => {}
            (Hole7::K2 | Hole7::K5, LoadedCertificate::Sharded(c)) => {
                assert_eq!(c.shards.len(), fixture.num_shards(), "{fixture:?}");
            }
            (f, _) => panic!("{f:?} decoded as the wrong kind"),
        }
    }
    let input = hole7_input(ID_END).unwrap();
    assert_eq!(input.clauses.len(), N_INPUTS);
    assert_eq!(input.id_start, ID_START);
}

#[test]
fn trailing_bytes_and_unknown_magic_are_refused() {
    let dir = std::env::temp_dir().join(format!("lrup-recursion-fixtures-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut bytes = std::fs::read(Hole7::Mono.path()).unwrap();
    bytes.push(0);
    let trailing = dir.join("trailing.cert");
    std::fs::write(&trailing, &bytes).unwrap();
    assert!(load_certificate(&trailing).is_err());
    let other = dir.join("other.cert");
    std::fs::write(&other, b"LRUPSHD9rest").unwrap();
    assert!(load_certificate(&other).is_err());
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn mono_verifies_natively() {
    let cert = mono();
    let input = hole7_input(cert.id_end).unwrap();
    verify(&input, &cert).expect("hole7.mono.cert verifies");
}

/// The sharded fixtures through `verify_sharded_parts`, with the shard layouts of the README.
#[test]
fn sharded_fixtures_verify_natively() {
    let layouts: [(Hole7, &[u32]); 2] = [
        (Hole7::K2, &[4742, 6729]),
        (Hole7::K5, &[1997, 3558, 4888, 6281, 6729]),
    ];
    for (fixture, id_ends) in layouts {
        let cert = fixture.load().unwrap().into_sharded().expect("sharded");
        let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
        let input_id_start = input.id_start as usize - input.clauses.len();
        let v = verify_sharded_parts(&input.clauses, input_id_start, &cert)
            .unwrap_or_else(|e| panic!("{fixture:?}: {e}"));
        let k = id_ends.len();
        assert_eq!(v.shards.len(), k);
        let mut id_start = ID_START;
        for (i, (shard, &id_end)) in v.shards.iter().zip(id_ends).enumerate() {
            let expected = ShardSpec {
                id_start,
                id_end,
                is_final: i + 1 == k,
                with_input: i == 0,
            };
            assert_eq!(shard.spec, expected, "{fixture:?} shard {i}");
            assert_ne!(shard.terminal_sum, Challenge::ZERO, "{fixture:?} shard {i}");
            id_start = id_end + 1;
        }
        let total: Challenge = v.shards.iter().map(|s| s.terminal_sum).sum();
        assert_eq!(total, Challenge::ZERO);
        eprintln!("{fixture:?}: K = {k}, verified in {:.2?}", v.elapsed);
    }
}

/// [`MonoStatement`] rebuilds the statement `lrup_backend_p3::verify` checks: the fixture
/// verifies against it under lrup's config and, converted, under the newtype; a different
/// `id_end` does not.
#[test]
fn mono_statement_and_newtype_match_lrup() {
    let cert = mono();
    let input = hole7_input(cert.id_end).unwrap();
    let st = MonoStatement::new(&input);
    assert_eq!((st.id_start, st.id_end), (ID_START, ID_END));
    let common = st.common(&cert.batch_proof.degree_bits);
    verify_batch(
        &make_config(),
        &st.airs,
        &cert.batch_proof,
        &st.public_values,
        &common,
    )
    .expect("verifies under lrup's config");

    let wrong = MonoStatement::new(&hole7_input(ID_END - 1).unwrap());
    assert!(
        verify_batch(
            &make_config(),
            &wrong.airs,
            &cert.batch_proof,
            &wrong.public_values,
            &common
        )
        .is_err()
    );

    let config = D3Config::lrup_inner();
    let proof = inner_proof(cert.batch_proof);
    let common = inner_common(common);
    verify_batch(&config, &st.airs, &proof, &st.public_values, &common)
        .expect("verifies under the newtype");
    // The mirrored FRI parameters restore the query paths (and recheck the query PoW).
    let paths = query_paths(&config, &st.airs, &st.public_values, &proof, &common)
        .expect("query paths restore");
    assert_eq!(paths.len(), FriParams::LRUP_INNER.num_queries);
}

/// The newtype's mirrored FRI parameters are lrup's: the fixture (made by the shipped binary
/// under `make_config`) verifies under a config built from the mirror, and not with one query
/// fewer or a different query PoW.
#[test]
fn mirrored_inner_parameters_match_make_config() {
    let cert = mono();
    let input = hole7_input(cert.id_end).unwrap();
    let st = MonoStatement::new(&input);
    let common = inner_common(st.common(&cert.batch_proof.degree_bits));
    let proof = inner_proof(cert.batch_proof);
    let mirror = D3Config::recursion_layer(FriParams::LRUP_INNER).unwrap();
    verify_batch(&mirror, &st.airs, &proof, &st.public_values, &common)
        .expect("verifies under the mirrored parameters");
    for params in [
        FriParams {
            num_queries: FriParams::LRUP_INNER.num_queries - 1,
            ..FriParams::LRUP_INNER
        },
        FriParams {
            query_pow_bits: 21,
            ..FriParams::LRUP_INNER
        },
        FriParams {
            max_log_arity: 2,
            ..FriParams::LRUP_INNER
        },
    ] {
        let other = D3Config::recursion_layer(params).unwrap();
        assert!(
            verify_batch(&other, &st.airs, &proof, &st.public_values, &common).is_err(),
            "{params:?}"
        );
    }
}
