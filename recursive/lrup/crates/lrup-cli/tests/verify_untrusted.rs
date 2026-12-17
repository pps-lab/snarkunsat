//! `starkunsat --verify` on untrusted certificate bytes: malformed input
//! must fail with exit code 1 and a message, never panic (exit 101).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

const TINY_CNF: &str = "\
p cnf 4 8
1 2 -3 0
-1 -2 3 0
2 3 -4 0
-2 -3 4 0
-1 -3 -4 0
1 3 4 0
-1 2 4 0
1 -2 -4 0
";

fn tmp(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("verify_untrusted");
    fs::create_dir_all(&dir).unwrap();
    dir.join(name)
}

/// Run `starkunsat --verify` on `cert` and return (exit code, stderr).
fn verify_bytes(name: &str, cert: &[u8]) -> (Option<i32>, String) {
    let cnf = tmp("tiny.cnf");
    fs::write(&cnf, TINY_CNF).unwrap();
    let cert_path = tmp(name);
    fs::write(&cert_path, cert).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_starkunsat"))
        .arg("--verify")
        .arg(&cnf)
        .arg(&cert_path)
        .output()
        .expect("failed to run starkunsat");
    (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// A file that stops inside the sharded magic: the version check must not
/// slice `[..8]` and panic.
#[test]
fn truncated_sharded_magic_is_an_error() {
    for (name, bytes) in [
        ("seven.cert", &b"LRUPSHD"[..]),
        ("old-version.cert", &b"LRUPSHD1"[..]),
        ("empty.cert", &b""[..]),
        ("junk.cert", &b"\x01\x02\x03"[..]),
    ] {
        let (code, stderr) = verify_bytes(name, bytes);
        assert_eq!(code, Some(1), "{name}: expected exit 1, got {code:?}; stderr:\n{stderr}");
        assert!(!stderr.contains("panicked"), "{name}: panicked:\n{stderr}");
    }
}
