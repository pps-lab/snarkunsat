//! The LogUp terminal mask (vendored fork
//! `terminal_mask.rs`) is gated on the hiding PCS: non-ZK certificates must
//! stay byte-identical to the ones the unmasked prover produces.
//!
//! The bytes are deterministic only on one thread: the query proof-of-work
//! grind is a parallel `find_any`. The pinned values were taken with the
//! CLI:
//!
//! ```text
//! RAYON_NUM_THREADS=1 zk-starkunsat --prove tiny.lrup -o tiny.cert
//!   2,539,463 B, sha256 747e1ccfca5a5655c122ce529893a967f48e459ed78ea4d73c335e9cebedf200
//! RAYON_NUM_THREADS=1 zk-starkunsat --prove --shard-ends 10,13 tiny.lrup -o tiny.shard.cert
//!   4,872,801 B, sha256 94d52e5271a6b6fc6e127d4d433a095b0a6138db2de468fc7526204d756ace72
//! ```
//!
//! (`tiny.lrup` is [`TINY`].) The test pins length and FNV-1a-64 of the same
//! bytes, produced here in a one-thread rayon pool.

use lrup_backend_p3::{prove, prove_sharded};
use lrup_core::parse_lrup;

const TINY: &str = "\
p cnf 4 8
1 1 2 -3 0
2 -1 -2 3 0
3 2 3 -4 0
4 -2 -3 4 0
5 -1 -3 -4 0
6 1 3 4 0
7 -1 2 4 0
8 1 -2 -4 0
9 1 2 0 1 6 3 0
10 1 3 0 9 8 6 0
11 1 0 10 9 4 8 0
12 2 0 11 7 5 3 0
13 0 11 12 2 4 5 0
";

fn fnv1a64(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

fn one_thread<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .expect("rayon pool")
        .install(f)
}

#[test]
fn nonzk_tiny_certificate_bytes_unchanged() {
    let bytes = one_thread(|| prove(&parse_lrup(TINY)).0.to_bytes());
    assert_eq!(bytes.len(), 2_539_463);
    assert_eq!(fnv1a64(&bytes), 0x5fa9_f2ab_9ce5_a88e);
}

#[test]
fn nonzk_sharded_tiny_certificate_bytes_unchanged() {
    let bytes = one_thread(|| prove_sharded(&parse_lrup(TINY), &[10, 13]).0.to_bytes());
    assert_eq!(bytes.len(), 4_872_801);
    assert_eq!(fnv1a64(&bytes), 0x5b8c_efe8_e0ea_c658);
}
