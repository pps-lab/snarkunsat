//! `verify_batch_shared_circuit` on every shard of the K = 2 and K = 5 fixtures.
//!
//! - Each shard's circuit executes, and its binding digest, `(alpha, beta)` and terminal sum
//!   equal the native values (`verify_sharded_parts`) and the golden vectors; so do its
//!   constraint-folding challenge, `zeta`, FRI batching challenge and FRI betas (golden). The
//!   equalities are constraints added to the circuit, so a successful execution proves them.
//! - The per-shard terminals sum to zero.
//! - Negatives: a wrong `(alpha, beta)` input, a modified terminal, a modified opened value, a
//!   modified Merkle sibling and a bad query PoW witness are each rejected.
//! - Ignored: one shard's circuit proved at D3 under `FriParams::recursion_from_env()` (default
//!   `RECURSION_PROVISIONAL`) and verified natively, with measurements (run explicitly):
//!
//! ```sh
//! cargo test --locked --release --test shard_leaf -- --ignored --nocapture --test-threads=1
//! ```

use std::time::Instant;

use lrup_backend_p3::{ShardedCertificate, ShardedVerification, verify_sharded_parts};
use lrup_core::VerifierInput;
use lrup_recursion::config::{D3Config, DIGEST, EF, F, FriParams, PERM, inner_common, inner_proof};
use lrup_recursion::fixtures::{Hole7, hole7_input};
use lrup_recursion::golden::{Golden, GoldenFile};
use lrup_recursion::mono::{TABLE_PACKING, prove_layer};
use lrup_recursion::shard::{
    ShardOutputs, ShardVerifierCircuit, shard_query_paths, shard_verifier_circuit,
};
use lrup_recursion::statement::{ShardStatement, shard_statements, statement_bus_layout};
use p3_batch_stark::{
    BatchProof, BusLayout, CommonData, SharedLookupChallenges, verify_batch_shared,
};
use p3_circuit::CircuitBuilder;
use p3_circuit::ops::{NpoTypeId, Poseidon2Trace};
use p3_circuit::tables::Traces;
use p3_field::PrimeCharacteristicRing;
use p3_recursion::pcs::FriQueryPaths;

/// One sharded fixture, verified natively, with its golden file.
struct Fixture {
    fixture: Hole7,
    input: VerifierInput,
    statements: Vec<ShardStatement>,
    layout: BusLayout,
    native: ShardedVerification,
    golden: GoldenFile,
}

impl Fixture {
    fn load(fixture: Hole7) -> Self {
        let cert = sharded(fixture);
        let input = hole7_input(cert.shards.last().unwrap().id_end).unwrap();
        let input_id_start = input.id_start as usize - input.clauses.len();
        let native = verify_sharded_parts(&input.clauses, input_id_start, &cert).unwrap();
        let statements = shard_statements(&input, &cert).unwrap();
        let layout = statement_bus_layout(&input).unwrap();
        let golden = GoldenFile::parse(
            &std::fs::read_to_string(Golden::path(fixture)).expect("golden file (tests/golden.rs)"),
        )
        .unwrap();
        Self {
            fixture,
            input,
            statements,
            layout,
            native,
            golden,
        }
    }

    fn shared(&self) -> SharedLookupChallenges<EF> {
        SharedLookupChallenges {
            alpha: self.native.alpha,
            beta: self.native.beta,
            layout: self.layout.clone(),
        }
    }

    /// Shard `i`'s proof (freshly decoded, so tests may tamper with it) and common data.
    fn shard(&self, i: usize) -> (BatchProof<D3Config>, CommonData<D3Config>) {
        let mut cert = sharded(self.fixture);
        let proof = cert.shards.swap_remove(i).batch_proof;
        let common = inner_common(self.statements[i].common(&proof.degree_bits));
        (inner_proof(proof), common)
    }

    fn paths(&self, i: usize) -> Vec<FriQueryPaths<F, DIGEST>> {
        let (proof, common) = self.shard(i);
        let st = &self.statements[i];
        shard_query_paths(
            &D3Config::lrup_inner(),
            &st.airs,
            &st.public_values,
            &proof,
            &common,
            &self.shared(),
        )
        .unwrap()
    }

    fn circuit(
        &self,
        i: usize,
        proof: &BatchProof<D3Config>,
        common: &CommonData<D3Config>,
        constrain: impl FnOnce(&mut CircuitBuilder<EF>, &ShardOutputs),
    ) -> ShardVerifierCircuit {
        let st = &self.statements[i];
        shard_verifier_circuit(
            &D3Config::lrup_inner(),
            &st.airs,
            &st.public_values,
            proof,
            common,
            &self.layout,
            (self.native.alpha, self.native.beta),
            constrain,
        )
        .expect("the shard circuit builds")
    }

    fn golden_ext(&self, key: String) -> EF {
        self.golden
            .ext(&key)
            .unwrap_or_else(|| panic!("golden {key}"))
    }
}

fn sharded(fixture: Hole7) -> ShardedCertificate {
    fixture.load().unwrap().into_sharded().unwrap()
}

/// Constrain `target == value`. Through an ALU difference rather than `connect(target,
/// const)`: aliasing a public-input target (alpha, beta) with a constant still executes, but both
/// the Const and the Public row then create the same witness on the witness bus, so the layer
/// proof is rejected natively (`TerminalSumNonZero`; `tests/leaf.rs`,
/// `public_input_aliasing_hazard`).
fn pin(circuit: &mut CircuitBuilder<EF>, target: p3_recursion::Target, value: EF) {
    let c = circuit.define_const(value);
    let difference = circuit.sub(target, c);
    circuit.assert_zero(difference);
}

/// The native values a shard's circuit must reproduce, pinned as constraints.
struct Expected {
    digest: [F; DIGEST],
    alpha: EF,
    beta: EF,
    terminal_sum: EF,
    constraint_challenge: EF,
    zeta: EF,
    fri_alpha: EF,
    fri_betas: Vec<EF>,
}

impl Expected {
    fn of(fx: &Fixture, i: usize) -> Self {
        let native = &fx.native.shards[i];
        let p = |k: &str| format!("shard.{i}.{k}");
        // Native and golden agree on everything both carry.
        assert_eq!(
            fx.golden.digest(&p("binding_digest")),
            Some(native.binding_digest)
        );
        assert_eq!(fx.golden.ext(&p("terminal_sum")), Some(native.terminal_sum));
        assert_eq!(fx.golden.ext("alpha"), Some(fx.native.alpha));
        assert_eq!(fx.golden.ext("beta"), Some(fx.native.beta));
        let rounds = fx.golden.get(&p("fri_rounds")).unwrap()[0] as usize;
        Self {
            digest: native.binding_digest,
            alpha: fx.native.alpha,
            beta: fx.native.beta,
            terminal_sum: native.terminal_sum,
            constraint_challenge: fx.golden_ext(p("constraint_challenge")),
            zeta: fx.golden_ext(p("zeta")),
            fri_alpha: fx.golden_ext(p("fri_alpha")),
            fri_betas: (0..rounds)
                .map(|r| fx.golden_ext(p(&format!("fri_beta.{r}"))))
                .collect(),
        }
    }

    fn pin_all(self) -> impl FnOnce(&mut CircuitBuilder<EF>, &ShardOutputs) {
        move |c, out| {
            for (t, v) in out.binding_digest.iter().zip(self.digest) {
                pin(c, *t, EF::from(v));
            }
            pin(c, out.alpha, self.alpha);
            pin(c, out.beta, self.beta);
            pin(c, out.terminal_sum, self.terminal_sum);
            pin(c, out.constraint_challenge, self.constraint_challenge);
            pin(c, out.zeta, self.zeta);
            pin(c, out.fri_alpha, self.fri_alpha);
            assert_eq!(out.fri_betas.len(), self.fri_betas.len());
            for (t, v) in out.fri_betas.iter().zip(self.fri_betas) {
                pin(c, *t, v);
            }
        }
    }
}

/// The rebuilt shard statements are the ones lrup verifies: each shard verifies under them
/// with the native `verify_batch_shared` and the shared pair, with lrup's terminal sum.
#[test]
fn shard_statements_match_native() {
    for fixture in [Hole7::K2, Hole7::K5] {
        let fx = Fixture::load(fixture);
        assert_eq!(fx.statements.len(), fixture.num_shards());
        let names: Vec<_> = fx.layout.buses().map(|(n, _)| n.to_owned()).collect();
        assert_eq!(names, ["copy", "mem", "range"], "buses by sorted name");
        for i in 0..fx.statements.len() {
            let (proof, common) = fx.shard(i);
            let st = &fx.statements[i];
            assert_eq!(st.spec, fx.native.shards[i].spec);
            let t = verify_batch_shared(
                &D3Config::lrup_inner(),
                &st.airs,
                &proof,
                &st.public_values,
                &common,
                &fx.shared(),
            )
            .unwrap();
            assert_eq!(t, fx.native.shards[i].terminal_sum, "{fixture:?} shard {i}");
        }
        assert_eq!(fx.input.clauses.len(), 204);
    }
}

/// Every shard of K = 2 and K = 5: the circuit executes with its outputs pinned to the native
/// and golden values, and the pinned terminals sum to zero.
#[test]
fn every_shard_circuit_matches_native_and_golden() {
    for fixture in [Hole7::K2, Hole7::K5] {
        let fx = Fixture::load(fixture);
        let mut total = EF::ZERO;
        for i in 0..fx.statements.len() {
            let expected = Expected::of(&fx, i);
            total += expected.terminal_sum;
            let (proof, common) = fx.shard(i);
            let start = Instant::now();
            let circuit = fx.circuit(i, &proof, &common, expected.pin_all());
            let build = start.elapsed();
            let paths = fx.paths(i);
            let start = Instant::now();
            circuit.run(&paths).unwrap_or_else(|e| {
                panic!("{fixture:?} shard {i}: the circuit disagrees with native: {e}")
            });
            eprintln!(
                "{fixture:?} shard {i}: build {build:.2?}, run {:.2?}",
                start.elapsed()
            );
        }
        assert_eq!(
            total,
            EF::ZERO,
            "{fixture:?}: the shards' terminals sum to zero"
        );
    }
}

/// The pins are not vacuous: pinning any one output to a wrong value fails execution.
#[test]
fn wrong_expected_outputs_fail() {
    let fx = Fixture::load(Hole7::K2);
    let i = 1;
    let paths = fx.paths(i);
    type Change = fn(&mut Expected);
    let cases: [(&str, Change); 5] = [
        ("binding digest", |e| e.digest[3] += F::ONE),
        ("alpha", |e| e.alpha += EF::ONE),
        ("terminal sum", |e| e.terminal_sum += EF::ONE),
        ("zeta", |e| e.zeta += EF::ONE),
        ("FRI beta", |e| e.fri_betas[0] += EF::ONE),
    ];
    for (what, change) in cases {
        let mut expected = Expected::of(&fx, i);
        change(&mut expected);
        let (proof, common) = fx.shard(i);
        let e = fx
            .circuit(i, &proof, &common, expected.pin_all())
            .run(&paths)
            .expect_err(what);
        eprintln!("wrong {what}: {e}");
    }
}

/// Negatives on a middle shard of K = 5 (honest query paths; each tamper is fed to the
/// circuit). Each must fail circuit execution; the proof tampers are also rejected natively.
#[test]
fn tampered_shards_are_rejected() {
    let fx = Fixture::load(Hole7::K5);
    let i = 2;
    let st = &fx.statements[i];
    let paths = fx.paths(i);
    let honest = {
        let (proof, common) = fx.shard(i);
        fx.circuit(i, &proof, &common, |_, _| {})
    };
    honest.run(&paths).expect("the honest shard passes");

    // A wrong (alpha, beta) input: the last two public inputs.
    for which in [2, 1] {
        let mut public = honest.public_inputs.clone();
        let n = public.len();
        public[n - which] += EF::ONE;
        let e = honest
            .run_with(&public, &paths)
            .expect_err("wrong shared pair");
        eprintln!("wrong {}: {e}", if which == 2 { "alpha" } else { "beta" });
    }

    let native_rejects = |proof: &BatchProof<D3Config>, common: &CommonData<D3Config>| {
        verify_batch_shared(
            &D3Config::lrup_inner(),
            &st.airs,
            proof,
            &st.public_values,
            common,
            &fx.shared(),
        )
        .is_err()
    };
    type Tamper = fn(&mut BatchProof<D3Config>);
    let tampers: [(&str, Tamper); 3] = [
        ("terminal", |p| {
            let t = p.lookup_terminals.iter_mut().flatten().next().unwrap();
            t.0 += EF::ONE;
        }),
        ("opened value", |p| {
            p.opened_values.instances[0].base_opened_values.trace_local[0] += EF::ONE;
        }),
        ("query PoW witness", |p| {
            p.opening_proof.query_pow_witness += F::ONE;
        }),
    ];
    for (what, tamper) in tampers {
        let (mut proof, common) = fx.shard(i);
        tamper(&mut proof);
        assert!(
            native_rejects(&proof, &common),
            "native accepts a changed {what}"
        );
        let e = fx
            .circuit(i, &proof, &common, |_, _| {})
            .run(&paths)
            .expect_err(what);
        eprintln!("changed {what}: {e}");
    }

    // A Merkle sibling of an input opening and of a commit-phase opening.
    for (input, place) in [(true, "input batch"), (false, "commit phase")] {
        let mut tampered = paths.clone();
        let chain = if input {
            &mut tampered[0].input[0]
        } else {
            &mut tampered[0].commit_phase[0]
        };
        chain[0][0] += F::ONE;
        let e = honest.run(&tampered).expect_err("changed sibling");
        eprintln!("changed {place} sibling: {e}");
    }
}

fn reset_peak_rss() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn peak_rss_mib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            let line = s.lines().find(|l| l.starts_with("VmHWM:"))?.to_owned();
            line.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .map_or(0, |kib| kib / 1024)
}

fn permutations(traces: &Traces<EF>) -> [usize; 2] {
    [PERM.for_challenger(), PERM].map(|config| {
        traces
            .non_primitive_trace::<Poseidon2Trace<F>>(&NpoTypeId::poseidon2_perm(config))
            .map_or(0, |t| t.operations.len())
    })
}

/// One shard's circuit (K = 5, a middle shard: every shard of a capped plan but the first and
/// last has this shape) proved at D3 as a recursion layer and verified natively.
#[test]
#[ignore = "proves a shard verifier circuit; run explicitly on one thread"]
fn prove_one_shard_circuit() {
    eprintln!(
        "threads: rayon {} (feature parallel: {})",
        std::thread::available_parallelism().map_or(0, |n| n.get()),
        cfg!(feature = "parallel")
    );
    let fx = Fixture::load(Hole7::K5);
    let i = 2;
    let (proof, common) = fx.shard(i);
    eprintln!("== K5 shard {i}: inner degree bits {:?}", proof.degree_bits);
    let expected = Expected::of(&fx, i);
    let paths = fx.paths(i);

    reset_peak_rss();
    let start = Instant::now();
    let circuit = fx.circuit(i, &proof, &common, expected.pin_all());
    eprintln!(
        "== circuit build {:.2?}, peak RSS {} MiB; public inputs {}, private inputs {}",
        start.elapsed(),
        peak_rss_mib(),
        circuit.public_inputs.len(),
        circuit.private_inputs.len()
    );

    reset_peak_rss();
    let start = Instant::now();
    let traces = circuit.run(&paths).expect("honest shard");
    let run = start.elapsed();
    let [challenger_perms, mmcs_perms] = permutations(&traces);
    let recompose_rows: usize = traces
        .non_primitive_traces
        .iter()
        .filter(|(id, _)| format!("{id:?}").to_lowercase().contains("recompose"))
        .map(|(_, t)| t.rows())
        .sum();
    eprintln!("== execution {run:.2?}, peak RSS {} MiB", peak_rss_mib());
    eprintln!(
        "   ops: witness {}, const {}, public {}, ALU {}, recompose rows {recompose_rows}",
        traces.witness_trace.num_rows(),
        traces.const_trace.values.len(),
        traces.public_trace.values.len(),
        traces.alu_trace.op_kind.len()
    );
    eprintln!(
        "   Poseidon2 permutations: challenger {challenger_perms}, MMCS/ordinary {mmcs_perms}"
    );

    reset_peak_rss();
    let params = FriParams::recursion_from_env();
    let layer_config = D3Config::recursion_layer(params).unwrap();
    let layer = prove_layer(&layer_config, &circuit.circuit, &traces).expect("the layer proves");
    let prove_rss = peak_rss_mib();
    eprintln!("== layer proof ({params:?}, table packing {TABLE_PACKING:?})");
    eprintln!(
        "   prepare {:.2?}, prove {:.2?}, native verify {:.2?}, peak RSS {prove_rss} MiB",
        layer.prepare, layer.prove, layer.verify
    );
    let rows: Vec<usize> = layer.proof.rows.iter().collect();
    eprintln!("   primitive table rows (Const, Public, ALU): {rows:?}");
    for entry in &layer.proof.non_primitives {
        eprintln!(
            "   non-primitive {}: {} rows, {} lanes",
            entry.op_type, entry.rows, entry.lanes
        );
    }
    eprintln!(
        "   committed degree bits per table: {:?}",
        layer.proof.proof.degree_bits
    );
    eprintln!(
        "   layer batch proof: {} bytes serialized",
        serialized_size(layer.proof.proof)
    );
}

/// Serialized size of a layer's batch proof: lrup's monolithic certificate encoding (bincode
/// 1, fixed-width) of the same `BatchProof` type, minus its 4-byte `id_end`.
fn serialized_size(proof: BatchProof<D3Config>) -> usize {
    let BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    } = proof;
    let cert = lrup_backend_p3::Certificate {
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
    };
    cert.to_bytes().len() - 4
}
