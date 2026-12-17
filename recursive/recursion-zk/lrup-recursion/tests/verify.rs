//! The output proof file and the native outer verifier (`src/proof_file.rs`, `src/verify.rs`,
//! the `lrup-recursion` binary).
//!
//! Each test proves a real tree of the hole7 fixture (the public-formula fixtures) with the key
//! tower's circuits (as `tests/keys.rs` does), wraps its root, encodes the SNARK file and a ZK
//! file of that wrap, and checks:
//!
//! - `k2_files_verify_and_negatives`: the SNARK file verifies through the library and the
//!   binary, with exactly (formula root, n, K); it is refused under `--zk`; the encoding is
//!   canonical (re-encodes to the same bytes, equals the derived `Serialize` with `stark_common`
//!   cleared). Refused: wrong CNFs (a changed, removed or swapped clause, another formula); a
//!   changed `formula_root`, `n` or `K` in the statement; a changed header (`K`, shard-0 or middle
//!   degree bits, an invalid one); the mode tag flipped (a version-1 ZK file); truncated,
//!   extended or malformed files (magic, version, tag, flags, a non-canonical element, a length
//!   bomb); corrupted proof bytes across the whole proof. Cross-mode: the wrap of a
//!   **public-formula** root, in the ZK layout, is refused by the ZK verifier (its keys are the
//!   private-formula tower's), and by the CNF verifier; a SNARK is refused by the ZK verifier.
//! - `k5_files_verify`: K = 5 (SNARK) through the library and the binary, with the verifier's
//!   wall time and peak RSS (from the binary) printed; a header claiming K = 4 and a wrong CNF
//!   are refused; the public-formula wrap is refused as a ZK file.
//!
//! The private-formula `--zk` files themselves (proved, verified without a CNF, opened against
//! the CNF) are `tests/private_formula.rs`.
//!
//! Run in release, alone, one test at a time:
//!
//! ```sh
//! cargo test --locked --release --test verify -- --test-threads=1 --nocapture
//! ```

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use bincode::Options;
use lrup_backend_p3::{ShardSpec, ShardedCertificate, ShardedVerification, verify_sharded_parts};
use lrup_core::VerifierInput;
use lrup_recursion::OutputMode;
use lrup_recursion::config::{D3Config, F, FriParams, inner_common, inner_proof};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::keys::{
    KeyTower, LineDegreeBits, Retain, TowerHeader, formula_input_degree_bits,
};
use lrup_recursion::leaf::{LeafOutputs, LeafShape, LeafWitness};
use lrup_recursion::mono::prove_layer_with_statement;
use lrup_recursion::node::{ProvedSubtree, RootOutputs, Subtree};
use lrup_recursion::formula::{FormulaOpening, ZkStatement, fresh_salt};
use lrup_recursion::keys::ZkHeader;
use lrup_recursion::outer_zk::{OuterZkConfig, WrapProof, WrapProver};
use lrup_recursion::proof_file::{
    self, FormatError, PREFIX_LEN, ProofFile, TAG_SNARK, TAG_ZK, ZK_PREFIX_LEN, decode,
    encode_snark, encode_zk,
};
use lrup_recursion::shard::shard_query_paths;
use lrup_recursion::statement::{ShardStatement, shard_statements, statement_bus_layout};
use lrup_recursion::tree::Tree;
use lrup_recursion::verify::{
    Keys, Verified, VerifyError, VerifyParams, verify_with, verify_zk_with,
};
use p3_batch_stark::{BatchProof, BusLayout, CommonData, SharedLookupChallenges};
use p3_field::{PrimeCharacteristicRing, PrimeField64};

// ---------------------------------------------------------------------------------------------
// Proving a tree (as `tests/keys.rs`)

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

    /// The header the prover writes: `K` and each variant's line-indexed degree bits.
    fn header(&self) -> TowerHeader {
        let middle = (self.k() > 1).then(|| LineDegreeBits::of_shape(&self.shape(1)));
        TowerHeader {
            num_shards: self.k(),
            shard0: LineDegreeBits::of_shape(&self.shape(0)),
            middle,
        }
    }
}

fn params() -> VerifyParams {
    VerifyParams::from_env()
}

fn layer() -> D3Config {
    D3Config::recursion_layer(FriParams::recursion_from_env()).unwrap()
}

/// What the pipeline outputs in SNARK mode, for one fixture: the header, the root's statement,
/// the root proof; and the wrap of that (public-formula) root with its statement.
struct Outputs {
    fx: Fixture,
    header: TowerHeader,
    statement: RootOutputs,
    root: Subtree,
    wrap: WrapProof,
    wrap_statement: ZkStatement,
}

impl Outputs {
    fn snark_file(&self) -> Vec<u8> {
        encode_snark(&self.header, &self.statement, &self.root.proof).unwrap()
    }

    /// The public-formula wrap in the ZK layout, its header claiming the formula's (public)
    /// T_input height: well formed, but not a private-formula proof.
    fn public_wrap_zk_file(&self) -> Vec<u8> {
        let header = ZkHeader {
            tower: self.header,
            input_degree_bits: formula_input_degree_bits(&self.fx.input),
        };
        encode_zk(&header, &self.wrap_statement, &self.wrap).unwrap()
    }
}

/// Prove `fixture`'s tree with the tower's circuits, then wrap the root.
fn prove(fixture: Hole7) -> Outputs {
    let t = Instant::now();
    let fx = Fixture::load(fixture);
    let k = fx.k();
    let layer = layer();
    let inner = D3Config::lrup_inner();
    let header = fx.header();
    let input = formula_input_degree_bits(&fx.input);
    let tower = KeyTower::derive(&header, input, &layer, Retain::Circuits).unwrap();

    let leaves: Vec<Subtree> = (0..k)
        .map(|i| {
            let circuit = tower.leaf(i).circuit.as_ref().unwrap();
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
            ProvedSubtree::new(
                prove_layer_with_statement(&layer, &circuit.circuit, &traces, &statement).unwrap(),
                statement,
            )
            .subtree
        })
        .collect();
    let tree = Tree::rfc6962(k).unwrap();
    let root = tree.fold(&mut |i| leaves[i].clone(), &mut |t, l, r| {
        let class = if t.len() == k {
            tower.root()
        } else {
            tower.node(t.start(), t.len()).unwrap()
        };
        class
            .circuit
            .as_ref()
            .unwrap()
            .prove(&layer, &[&l, &r])
            .unwrap()
            .subtree
    });
    let statement = RootOutputs::from_statement(&root.statement).unwrap();
    let wrapped = WrapProver::new(tower.root_key(), &OuterZkConfig::PRODUCTION)
        .unwrap()
        .prove(&root)
        .unwrap();
    eprintln!("{fixture:?}: tree + wrap proved in {:.1?}", t.elapsed());
    Outputs {
        fx,
        header,
        statement,
        root,
        wrap: wrapped.proof,
        wrap_statement: wrapped.statement,
    }
}

// ---------------------------------------------------------------------------------------------
// Helpers

/// A SNARK file with its statement or header replaced (the proof unchanged).
fn reencode(file: &[u8], edit: impl FnOnce(&mut TowerHeader, &mut RootOutputs)) -> Vec<u8> {
    let ProofFile::Snark {
        mut header,
        mut statement,
        proof,
    } = decode(file).unwrap()
    else {
        panic!("a SNARK file");
    };
    edit(&mut header, &mut statement);
    ProofFile::Snark {
        header,
        statement,
        proof,
    }
    .encode()
    .unwrap()
}

/// The public-formula wrap's ZK file is refused by every verifier: the ZK verifier (its keys are
/// the private-formula tower's, so the wrap key differs) and the CNF verifier.
fn public_wrap_refused(out: &Outputs, params: &VerifyParams) {
    let zk = out.public_wrap_zk_file();
    match verify_zk_with(&zk, params) {
        Err(VerifyError::Proof(e)) => eprintln!("public-formula wrap as a ZK file: {e}"),
        Err(e) => panic!("public-formula wrap refused for the wrong reason: {e}"),
        Ok(_) => panic!("a public-formula wrap verified as a private-formula ZK proof"),
    }
    for require_zk in [false, true] {
        expect_err(
            verify_with(&out.fx.input, &zk, require_zk, params),
            "a ZK file with a CNF",
            |e| matches!(e, VerifyError::ZkWithCnf),
        );
    }
}

/// The CNF with a changed clause list (the parser's `id_start` follows the clause count).
fn with_clauses(cnf: &VerifierInput, edit: impl FnOnce(&mut Vec<Vec<i32>>)) -> VerifierInput {
    let mut clauses = cnf.clauses.clone();
    edit(&mut clauses);
    VerifierInput {
        id_start: clauses.len() as u32 + 1,
        clauses,
        id_end: 0,
    }
}

/// The pigeonhole formula PHP(holes + 1, holes) in DIMACS, as `holeN.cnf` is.
fn pigeonhole(holes: usize) -> String {
    let pigeons = holes + 1;
    let var = |p: usize, h: usize| (p * holes + h + 1) as i64;
    let mut clauses: Vec<Vec<i64>> = (0..pigeons)
        .map(|p| (0..holes).map(|h| var(p, h)).collect())
        .collect();
    for h in 0..holes {
        for p in 0..pigeons {
            for q in p + 1..pigeons {
                clauses.push(vec![-var(p, h), -var(q, h)]);
            }
        }
    }
    let mut out = format!("p cnf {} {}\n", pigeons * holes, clauses.len());
    for c in clauses {
        for l in c {
            out.push_str(&format!("{l} "));
        }
        out.push_str("0\n");
    }
    out
}

fn tmp(name: &str) -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join(name)
}

struct Cli {
    code: i32,
    stdout: String,
    stderr: String,
}

fn cli(args: &[&str]) -> Cli {
    let out = Command::new(env!("CARGO_BIN_EXE_lrup-recursion"))
        .args(args)
        .output()
        .unwrap();
    Cli {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// `lrup-recursion --verify cnf proof` (a SNARK), which must succeed with exactly `statement`.
fn cli_verifies(cnf: &Path, proof: &Path, mode: OutputMode, statement: &RootOutputs) {
    let args = vec!["--verify", cnf.to_str().unwrap(), proof.to_str().unwrap()];
    let t = Instant::now();
    let out = cli(&args);
    let wall = t.elapsed();
    assert_eq!(out.code, 0, "{args:?}: {}{}", out.stdout, out.stderr);
    let tag = match mode {
        OutputMode::Snark => "VERIFIED SNARK",
        OutputMode::Zk => "VERIFIED ZK",
    };
    assert!(out.stdout.contains(tag), "{}", out.stdout);
    let root: Vec<String> = statement
        .formula_root
        .iter()
        .map(|e| format!("{:016x}", e.as_canonical_u64()))
        .collect();
    assert!(
        out.stdout
            .contains(&format!("formula_root = {}", root.join(":")))
    );
    assert!(
        out.stdout
            .contains(&format!("n (input clauses) = {}", statement.n))
    );
    assert!(
        out.stdout
            .contains(&format!("K (shards) = {}", statement.num_shards))
    );
    eprintln!(
        "CLI --verify ({mode:?}): wall {wall:.2?}\n{}",
        out.stdout.trim_end()
    );
}

/// `lrup-recursion` with `args` must fail with exit code `code`, saying `needle`.
fn cli_fails(args: &[&str], code: i32, needle: &str) {
    let out = cli(args);
    assert_eq!(out.code, code, "{args:?}: {}{}", out.stdout, out.stderr);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(text.contains(needle), "{args:?}: {text:?} lacks {needle:?}");
}

fn assert_verified(v: &Verified, mode: OutputMode, out: &Outputs) {
    assert_eq!(v.mode, mode);
    assert_eq!(v.statement, out.statement);
    assert_eq!(v.header, out.header);
}

#[track_caller]
fn expect_err(r: Result<Verified, VerifyError>, what: &str, ok: impl Fn(&VerifyError) -> bool) {
    match r {
        Err(e) if ok(&e) => {}
        Err(e) => panic!("{what}: refused for the wrong reason: {e}"),
        Ok(v) => panic!("{what}: accepted ({:?})", v.mode),
    }
}

/// Every check of the file-format negatives (cheap: no keys needed).
fn format_negatives(file: &[u8], cnf: &VerifierInput, keys: &Keys) {
    let fmt =
        |r: Result<Verified, VerifyError>, what: &str, want: &dyn Fn(&FormatError) -> bool| {
            expect_err(r, what, |e| matches!(e, VerifyError::Format(f) if want(f)));
        };
    let body = file.len() - PREFIX_LEN;
    let edited = |at: usize, bytes: &[u8]| {
        let mut f = file.to_vec();
        f[at..at + bytes.len()].copy_from_slice(bytes);
        f
    };
    // Truncation and extension, anywhere.
    for cut in [
        0,
        5,
        8,
        PREFIX_LEN - 1,
        PREFIX_LEN,
        PREFIX_LEN + 1,
        file.len() / 2,
        file.len() - 1,
    ] {
        fmt(
            keys.verify(cnf, &file[..cut], false),
            &format!("truncated at {cut}"),
            &|f| {
                matches!(
                    f,
                    FormatError::Truncated { .. } | FormatError::ProofLength { .. }
                )
            },
        );
    }
    let mut longer = file.to_vec();
    longer.push(0);
    fmt(
        keys.verify(cnf, &longer, false),
        "one trailing byte",
        &|f| matches!(f, FormatError::ProofLength { .. }),
    );
    // A declared length matching the extension: the bincode must still end exactly.
    let mut padded = longer.clone();
    padded[78..86].copy_from_slice(&(body as u64 + 1).to_le_bytes());
    fmt(
        keys.verify(cnf, &padded, false),
        "trailing byte inside the proof",
        &|f| matches!(f, FormatError::Proof(_)),
    );
    fmt(keys.verify(cnf, &edited(0, b"X"), false), "magic", &|f| {
        *f == FormatError::BadMagic
    });
    fmt(
        keys.verify(cnf, b"not a proof", false),
        "short garbage",
        &|f| *f == FormatError::BadMagic,
    );
    fmt(
        keys.verify(cnf, &edited(8, &2u16.to_le_bytes()), false),
        "version 2",
        &|f| *f == FormatError::UnsupportedVersion(2),
    );
    for tag in [0u8, 3, 0xff] {
        fmt(
            keys.verify(cnf, &edited(10, &[tag]), false),
            &format!("tag {tag}"),
            &|f| *f == FormatError::UnknownMode(tag),
        );
    }
    fmt(
        keys.verify(cnf, &edited(18, &[2]), false),
        "presence flag 2",
        &|f| *f == FormatError::BadPresenceFlag(2),
    );
    fmt(
        keys.verify(cnf, &edited(22, &F::ORDER_U64.to_le_bytes()), false),
        "root = p",
        &|f| *f == FormatError::NonCanonical { slot: 0 },
    );
    fmt(
        keys.verify(cnf, &edited(78, &u64::MAX.to_le_bytes()), false),
        "length u64::MAX",
        &|f| matches!(f, FormatError::TooLarge { .. }),
    );
    // Length bombs inside the bincode: every 8-byte window of the proof's first 1 KiB set to
    // u64::MAX (a Vec length prefix among them) must fail fast without allocating.
    let t = Instant::now();
    for at in (PREFIX_LEN..PREFIX_LEN + 1024.min(body)).step_by(8) {
        let r = keys.verify(cnf, &edited(at, &u64::MAX.to_le_bytes()), false);
        assert!(r.is_err(), "u64::MAX at {at} accepted");
    }
    eprintln!("length-bomb sweep: {:.2?}", t.elapsed());
}

/// Flip one bit at `count` positions spread over the proof (and the first 256 bytes of it);
/// every one must be refused.
fn corruption_sweep(file: &[u8], cnf: &VerifierInput, keys: &Keys, count: usize) {
    let body = file.len() - PREFIX_LEN;
    let mut positions: Vec<usize> = (0..256.min(body)).step_by(16).collect();
    positions.extend((0..count).map(|i| i * body / count));
    positions.push(body - 1);
    let t = Instant::now();
    let mut decode_refused = 0;
    for (n, at) in positions.iter().enumerate() {
        let mut f = file.to_vec();
        f[PREFIX_LEN + at] ^= 1 << (n % 8);
        match keys.verify(cnf, &f, false) {
            Ok(_) => panic!("a bit flip at proof byte {at} still verifies"),
            Err(VerifyError::Format(_)) => decode_refused += 1,
            Err(_) => {}
        }
    }
    eprintln!(
        "corruption sweep: {} flips refused ({decode_refused} at decoding) in {:.2?}",
        positions.len(),
        t.elapsed()
    );
}

// ---------------------------------------------------------------------------------------------
// K = 2

#[test]
fn k2_files_verify_and_negatives() {
    let out = prove(Hole7::K2);
    let cnf = &out.fx.input;
    let params = params();
    let snark = out.snark_file();
    let zk = out.public_wrap_zk_file();
    eprintln!(
        "K = 2 files: SNARK {} bytes, (public-formula) ZK {} bytes",
        snark.len(),
        zk.len()
    );

    // The format: canonical, and the proof bytes are the derived `Serialize` with
    // `stark_common` cleared.
    let derived = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_little_endian();
    match decode(&snark).unwrap() {
        decoded @ ProofFile::Snark { .. } => {
            assert_eq!(&decoded.encode().unwrap(), &snark);
            let ProofFile::Snark {
                header,
                statement,
                proof,
            } = decoded
            else {
                unreachable!()
            };
            assert_eq!(header, out.header);
            assert_eq!(statement, out.statement);
            let body = derived.serialize(&proof).unwrap();
            assert_eq!(&snark[PREFIX_LEN..], &body[..], "SNARK proof bytes");
        }
        other => panic!("{other:?}"),
    }
    match decode(&zk).unwrap() {
        decoded @ ProofFile::Zk { .. } => {
            assert_eq!(&decoded.encode().unwrap(), &zk);
            let ProofFile::Zk {
                header,
                statement,
                proof,
            } = decoded
            else {
                unreachable!()
            };
            assert_eq!(header.tower, out.header);
            assert_eq!(statement, out.wrap_statement);
            let body = derived.serialize(&proof).unwrap();
            assert_eq!(&zk[ZK_PREFIX_LEN..], &body[..], "ZK proof bytes");
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(&snark[..8], &proof_file::MAGIC);
    assert_eq!(snark[10], TAG_SNARK);
    assert_eq!(zk[10], TAG_ZK);

    // The SNARK verifies through the library, with exactly the statement and mode.
    let v = verify_with(cnf, &snark, false, &params).unwrap();
    assert_verified(&v, OutputMode::Snark, &out);
    eprintln!(
        "K = 2 SNARK: checks {:.2?}, keys {:.2?}, proof {:.2?}",
        v.checks_time, v.keys_time, v.proof_time
    );
    // A SNARK under --zk, and as a ZK file.
    expect_err(
        verify_with(cnf, &snark, true, &params),
        "SNARK under --zk",
        |e| matches!(e, VerifyError::NotZk),
    );
    assert!(matches!(
        verify_zk_with(&snark, &params),
        Err(VerifyError::NotZk)
    ));
    public_wrap_refused(&out, &params);

    // One set of keys for the negatives that keep the header.
    let keys = Keys::derive(cnf, &out.header, &params).unwrap();
    assert_verified(
        &keys.verify(cnf, &snark, false).unwrap(),
        OutputMode::Snark,
        &out,
    );

    // Wrong CNFs.
    {
        let file = snark.clone();
        let changed = with_clauses(cnf, |c| c[3][0] = -c[3][0]);
        expect_err(
            keys.verify(&changed, &file, false),
            "a changed literal",
            |e| matches!(e, VerifyError::FormulaRoot),
        );
        let swapped = with_clauses(cnf, |c| c.swap(0, 1));
        expect_err(
            keys.verify(&swapped, &file, false),
            "two clauses swapped",
            |e| matches!(e, VerifyError::FormulaRoot),
        );
        let removed = with_clauses(cnf, |c| {
            c.pop();
        });
        expect_err(
            keys.verify(&removed, &file, false),
            "a removed clause",
            |e| matches!(e, VerifyError::ClauseCount { .. }),
        );
        // A removed clause, with the statement's n following it: the commitment differs.
        let n_follows = reencode(&file, |_, s| s.n -= 1);
        expect_err(
            verify_with(&removed, &n_follows, false, &params),
            "a removed clause, n adjusted",
            |e| matches!(e, VerifyError::FormulaRoot),
        );
        let hole6 = lrup_core::parse_dimacs(&pigeonhole(6), 0);
        expect_err(keys.verify(&hole6, &file, false), "hole6", |e| {
            matches!(e, VerifyError::ClauseCount { .. })
        });

        // A changed statement.
        let root = reencode(&file, |_, s| s.formula_root[2] += F::ONE);
        expect_err(keys.verify(cnf, &root, false), "formula_root", |e| {
            matches!(e, VerifyError::FormulaRoot)
        });
        let n = reencode(&file, |_, s| s.n += 1);
        expect_err(keys.verify(cnf, &n, false), "n", |e| {
            matches!(e, VerifyError::ClauseCount { .. })
        });
        let k = reencode(&file, |_, s| s.num_shards = 3);
        expect_err(keys.verify(cnf, &k, false), "statement K", |e| {
            matches!(e, VerifyError::ShardCount { .. })
        });

        // A changed header: K alone; K with the statement (a K = 3 tower: the proof fails); an
        // invalid degree bit; shard 0's and the middle variant's line degree bits (other keys:
        // the proof fails).
        let hk = reencode(&file, |h, _| h.num_shards = 3);
        expect_err(verify_with(cnf, &hk, false, &params), "header K", |e| {
            matches!(e, VerifyError::ShardCount { .. })
        });
        let both = reencode(&file, |h, s| {
            h.num_shards = 3;
            s.num_shards = 3;
        });
        expect_err(
            verify_with(cnf, &both, false, &params),
            "K = 3 throughout",
            |e| matches!(e, VerifyError::Proof(_)),
        );
        let one = reencode(&file, |h, s| {
            h.num_shards = 1;
            h.middle = None;
            s.num_shards = 1;
        });
        expect_err(
            verify_with(cnf, &one, false, &params),
            "K = 1 throughout",
            |e| matches!(e, VerifyError::Proof(_)),
        );
        let invalid = reencode(&file, |h, _| h.shard0.hint = 200);
        expect_err(
            verify_with(cnf, &invalid, false, &params),
            "degree bits 200",
            |e| matches!(e, VerifyError::FormulaCommitment(_)),
        );
        let no_middle = reencode(&file, |h, _| h.middle = None);
        expect_err(
            verify_with(cnf, &no_middle, false, &params),
            "no middle",
            |e| matches!(e, VerifyError::Keys(_)),
        );
        let s0 = reencode(&file, |h, _| h.shard0.derived += 1);
        expect_err(verify_with(cnf, &s0, false, &params), "shard-0 bits", |e| {
            matches!(e, VerifyError::Proof(_))
        });
        let mid = reencode(&file, |h, _| h.middle.as_mut().unwrap().conflict += 1);
        expect_err(verify_with(cnf, &mid, false, &params), "middle bits", |e| {
            matches!(e, VerifyError::Proof(_))
        });
        // A header that differs from the keys' is refused by `Keys::verify`.
        expect_err(
            keys.verify(cnf, &s0, false),
            "keys for another header",
            |e| matches!(e, VerifyError::KeysMismatch),
        );

        // The mode tag flipped: a version-1 ZK file (the earlier public-formula layout).
        let mut flipped = file.clone();
        flipped[10] = TAG_ZK;
        for require_zk in [false, true] {
            expect_err(
                keys.verify(cnf, &flipped, require_zk),
                "SNARK tagged ZK",
                |e| matches!(e, VerifyError::Format(FormatError::LegacyZk)),
            );
        }
        assert!(matches!(
            verify_zk_with(&flipped, &params),
            Err(VerifyError::Format(FormatError::LegacyZk))
        ));

        format_negatives(&file, cnf, &keys);
        corruption_sweep(&file, cnf, &keys, 100);
    }

    // The binary.
    let cnf_path = Hole7::K2.path().with_file_name("hole7.cnf");
    let (snark_path, zk_path) = (tmp("k2.snark.proof"), tmp("k2.zk.proof"));
    std::fs::write(&snark_path, &snark).unwrap();
    std::fs::write(&zk_path, &zk).unwrap();
    cli_verifies(&cnf_path, &snark_path, OutputMode::Snark, &out.statement);
    let (c, s, z) = (
        cnf_path.to_str().unwrap(),
        snark_path.to_str().unwrap(),
        zk_path.to_str().unwrap(),
    );
    // `--verify --zk` takes the proof alone, refuses a SNARK, and refuses the public-formula
    // wrap; a ZK file with a CNF is refused with a pointer to `--verify --zk`.
    cli_fails(&["--verify", c, s, "--zk"], 2, "takes only <out.proof>");
    cli_fails(&["--verify", "--zk", s], 1, "requires a zero-knowledge");
    cli_fails(&["--verify", "--zk", z], 1, "VERIFICATION FAILED");
    cli_fails(&["--verify", c, z], 1, "without a CNF");
    // `--check-formula` refuses a SNARK file (its formula is public).
    let opening = tmp("k2.snark.proof.fopen");
    FormulaOpening {
        n: out.statement.n,
        salt: fresh_salt().unwrap(),
    }
    .write(&opening)
    .unwrap();
    cli_fails(
        &["--check-formula", c, opening.to_str().unwrap(), s],
        1,
        "FORMULA CHECK FAILED",
    );
    cli_fails(
        &["--plan", "x.lrup", "--mem-budget", "8G", "--input-cap", "20"],
        2,
        "--input-cap applies to --zk only",
    );
    let hole6 = tmp("hole6.cnf");
    std::fs::write(&hole6, pigeonhole(6)).unwrap();
    cli_fails(&["--verify", hole6.to_str().unwrap(), s], 1, "the CNF has");
    let changed = tmp("hole7.changed.cnf");
    let text = std::fs::read_to_string(&cnf_path).unwrap();
    std::fs::write(
        &changed,
        text.replacen("-1     -8    0", "-1     -9    0", 1),
    )
    .unwrap();
    cli_fails(
        &["--verify", changed.to_str().unwrap(), s],
        1,
        "not this CNF's",
    );
    let bad_cnf = tmp("bad.cnf");
    std::fs::write(&bad_cnf, "p cnf 2 2\n1 0\n").unwrap();
    cli_fails(
        &["--verify", bad_cnf.to_str().unwrap(), s],
        1,
        "malformed CNF",
    );
    let truncated = tmp("k2.truncated.proof");
    std::fs::write(&truncated, &snark[..snark.len() - 1]).unwrap();
    cli_fails(
        &["--verify", c, truncated.to_str().unwrap()],
        1,
        "malformed proof file",
    );
    let flipped = tmp("k2.flipped.proof");
    let mut f = zk.clone();
    f[10] = TAG_SNARK;
    std::fs::write(&flipped, &f).unwrap();
    cli_fails(
        &["--verify", c, flipped.to_str().unwrap()],
        1,
        "VERIFICATION FAILED",
    );
    cli_fails(&["--verify", c, "/nonexistent/x.proof"], 1, "reading");
    cli_fails(&["--verify", c], 2, "Usage");
    cli_fails(&["--frobnicate"], 2, "Usage");
    cli_fails(
        &[
            "--prove",
            "/nonexistent/x.lrup",
            "--mem-budget",
            "8G",
            "--zk",
            "-o",
            "o.proof",
        ],
        1,
        "error reading",
    );
    cli_fails(
        &[
            "--prove",
            "x.lrup",
            "--mem-budget",
            "8G",
            "--workers",
            "0",
            "-o",
            "o.proof",
        ],
        2,
        "invalid --workers",
    );
    cli_fails(
        &[
            "--prove",
            "/nonexistent/x.lrup",
            "--mem-budget",
            "8G",
            "--workers",
            "2",
            "-o",
            "o.proof",
        ],
        1,
        "error reading",
    );
    cli_fails(
        &["--plan", "x.lrup", "--mem-budget", "8G", "--workers", "two"],
        2,
        "invalid --workers",
    );
    cli_fails(&["--prove", "x.lrup", "-o", "o.proof"], 2, "--mem-budget");
    cli_fails(
        &[
            "--plan",
            "/nonexistent/x.lrup",
            "--mem-budget",
            "8G",
            "--zk",
        ],
        1,
        "error reading",
    );
    cli_fails(
        &["--plan", "x.lrup", "--shard-caps", "19,23"],
        2,
        "--shard-caps requires",
    );
    cli_fails(
        &["--plan", "x.lrup", "--mem-budget", "lots"],
        2,
        "invalid --mem-budget",
    );
}

// ---------------------------------------------------------------------------------------------
// K = 5

#[test]
fn k5_files_verify() {
    let out = prove(Hole7::K5);
    let cnf = &out.fx.input;
    let params = params();
    let cnf_path = Hole7::K5.path().with_file_name("hole7.cnf");
    {
        let mode = OutputMode::Snark;
        let file = out.snark_file();
        let t = Instant::now();
        let v = verify_with(cnf, &file, false, &params).unwrap();
        assert_verified(&v, mode, &out);
        eprintln!(
            "K = 5 {mode:?}: {} bytes; library verify {:.2?} (checks {:.2?}, keys {:.2?}, proof {:.2?})",
            file.len(),
            t.elapsed(),
            v.checks_time,
            v.keys_time,
            v.proof_time
        );
        let path = tmp(&format!("k5.{mode:?}.proof"));
        std::fs::write(&path, &file).unwrap();
        cli_verifies(&cnf_path, &path, mode, &out.statement);

        let k4 = reencode(&file, |h, s| {
            h.num_shards = 4;
            s.num_shards = 4;
        });
        expect_err(
            verify_with(cnf, &k4, false, &params),
            "K = 4 throughout",
            |e| matches!(e, VerifyError::Proof(_)),
        );
        let swapped = with_clauses(cnf, |c| c.swap(10, 11));
        expect_err(
            verify_with(&swapped, &file, false, &params),
            "swapped clauses",
            |e| matches!(e, VerifyError::FormulaRoot),
        );
    }
    public_wrap_refused(&out, &params);
}
