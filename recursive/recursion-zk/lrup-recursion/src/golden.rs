//! Golden transcript vectors: the values the native verifier's Fiat-Shamir
//! transcript produces for each fixture certificate, recorded by running the native verifier
//! itself with an instrumented challenger.
//!
//! # How the values are obtained
//!
//! [`TapChallenger`] wraps lrup's challenger (`DuplexChallenger<Goldilocks, Poseidon2, 12, 6>`)
//! and logs every base-field observation and every sample, delegating each to the wrapped
//! challenger unchanged. [`TapConfig`] is a `StarkConfig` with lrup's own PCS object (taken from
//! `make_config()`) and this challenger. The vendored `p3_batch_stark::verify_batch` /
//! `verify_batch_shared` (and inside them rc.2's `TwoAdicFriPcs::verify`) then run unmodified,
//! and the log is cut into the transcript's challenges in the order the protocol draws them:
//!
//! ```text
//!     [standalone only: lookup alpha, lookup beta]
//!     constraint-folding challenge, zeta,
//!     FRI batching challenge, one FRI beta per commit round,
//!     query PoW (bits sampled after the witness), one index per query
//! ```
//!
//! Extension challenges are drawn coefficient by coefficient (the default
//! `sample_algebra_element`, which is what `DuplexChallenger` does too), and the cut checks that
//! the log holds exactly the expected number of draws, so an extra or missing sample anywhere
//! fails loudly. Nothing in `lrup/` or the vendored crate is modified.
//!
//! The binding digests, `B`, the shared `(alpha, beta)` and the terminal sums come from
//! `lrup_backend_p3::verify_sharded_parts`, the native reference.
//!
//! # File format
//!
//! `fixtures/golden/<fixture>.golden`: UTF-8 text, one `key value...` record per line, `#` for
//! comments. Every value is a decimal integer: field elements are canonical `u64`s, extension
//! elements their three basis coefficients (`c0 c1 c2`, `x^3 = x + 1`), digests their six
//! elements. The file is tied to the fixture's bytes by `fixture_len` and `fixture_digest` (a
//! Poseidon2 sponge over the bytes, [`fixture_digest`]): the fixtures are not byte-reproducible
//! (the PoW grind is a parallel search), so a regenerated fixture needs regenerated vectors.

use std::fmt::Write as _;
use std::sync::{Arc, Mutex};

use lrup_backend_p3::{
    Cap, Challenge, Digest, MyConfig, MyHash, ShardedCertificate, make_config, poseidon_perm,
    verify_sharded_parts,
};
use lrup_core::VerifierInput;
use p3_batch_stark::common::GlobalPreprocessed;
use p3_batch_stark::{
    BatchProof, CommonData, StarkGenericConfig, verify_batch, verify_batch_shared,
};
use p3_challenger::{CanObserve, CanSample, CanSampleBits, FieldChallenger, GrindingChallenger};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_symmetric::{CryptographicHasher, MerkleCap};
use p3_uni_stark::StarkConfig;

use crate::config::{Challenger, DIGEST, EF, F, NativePcs};
use crate::fixtures::{Hole7, hole7_input};
use crate::statement::{MonoStatement, shard_statements};

/// One challenger interaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// A base-field element absorbed.
    Observe(F),
    /// A base-field element squeezed.
    Sample(F),
    /// `bits` low bits of the immediately preceding [`Event::Sample`].
    SampleBits { bits: usize, value: usize },
}

/// lrup's challenger with every interaction logged (module docs). Clones share the log.
#[derive(Clone)]
pub struct TapChallenger {
    inner: Challenger,
    log: Arc<Mutex<Vec<Event>>>,
}

impl TapChallenger {
    pub fn new(inner: Challenger) -> Self {
        Self {
            inner,
            log: Arc::default(),
        }
    }

    fn record(&self, event: Event) {
        self.log.lock().expect("tap log").push(event);
    }

    /// Take the log recorded so far, leaving it empty.
    pub fn take_log(&self) -> Vec<Event> {
        std::mem::take(&mut *self.log.lock().expect("tap log"))
    }
}

impl CanObserve<F> for TapChallenger {
    fn observe(&mut self, value: F) {
        self.record(Event::Observe(value));
        self.inner.observe(value);
    }
}

impl CanObserve<Cap> for TapChallenger {
    /// As `DuplexChallenger` observes a cap: every root, element by element.
    fn observe(&mut self, cap: Cap) {
        CanObserve::<&Cap>::observe(self, &cap);
    }
}

impl CanObserve<&MerkleCap<F, [F; DIGEST]>> for TapChallenger {
    fn observe(&mut self, cap: &MerkleCap<F, [F; DIGEST]>) {
        for digest in cap.roots() {
            for &value in digest {
                CanObserve::<F>::observe(self, value);
            }
        }
    }
}

impl<A: BasedVectorSpace<F>> CanSample<A> for TapChallenger {
    /// Coefficient by coefficient, as `DuplexChallenger`'s `CanSample<EF>` does.
    fn sample(&mut self) -> A {
        A::from_basis_coefficients_fn(|_| {
            let value: F = self.inner.sample();
            self.record(Event::Sample(value));
            value
        })
    }
}

impl CanSampleBits<usize> for TapChallenger {
    /// As `DuplexChallenger::sample_bits`: one base sample, masked.
    fn sample_bits(&mut self, bits: usize) -> usize {
        assert!(bits < usize::BITS as usize);
        assert!((1u64 << bits) < F::ORDER_U64);
        let sample: F = CanSample::<F>::sample(self);
        let value = sample.as_canonical_u64() as usize & ((1 << bits) - 1);
        self.record(Event::SampleBits { bits, value });
        value
    }
}

impl FieldChallenger<F> for TapChallenger {}

impl GrindingChallenger for TapChallenger {
    type Witness = F;

    /// Verification never grinds; delegated for completeness.
    fn grind(&mut self, bits: usize) -> F {
        let witness = self.inner.grind(bits);
        CanObserve::<F>::observe(self, witness);
        assert_eq!(CanSampleBits::<usize>::sample_bits(self, bits), 0);
        witness
    }
}

/// lrup's PCS with the logging challenger.
pub type TapConfig = StarkConfig<NativePcs, EF, TapChallenger>;

/// lrup's own config object, with its challenger wrapped (module docs).
pub fn tap_config() -> (TapConfig, TapChallenger) {
    let config = make_config();
    let tap = TapChallenger::new(config.initialise_challenger());
    let tapped = StarkConfig::new(config.pcs().clone(), tap.clone())
        .with_lookup_proof_of_work_bits(config.lookup_proof_of_work_bits())
        .with_ood_proof_of_work_bits(config.ood_proof_of_work_bits());
    (tapped, tap)
}

/// An lrup batch proof under [`TapConfig`] (the field types are identical).
pub fn tap_proof(proof: BatchProof<MyConfig>) -> BatchProof<TapConfig> {
    let BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    } = proof;
    BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    }
}

/// lrup's verifier common data under [`TapConfig`].
pub fn tap_common(common: CommonData<MyConfig>) -> CommonData<TapConfig> {
    let CommonData {
        preprocessed,
        lookups,
    } = common;
    CommonData {
        preprocessed: preprocessed.map(|p| {
            let GlobalPreprocessed {
                commitment,
                instances,
                matrix_to_instance,
            } = p;
            GlobalPreprocessed {
                commitment,
                instances,
                matrix_to_instance,
            }
        }),
        lookups,
    }
}

/// The challenges one batch proof's transcript draws (module docs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranscriptValues {
    /// The batch's own lookup pair: standalone proofs only (a shard absorbs the shared pair).
    pub lookup_pair: Option<(EF, EF)>,
    pub constraint_challenge: EF,
    pub zeta: EF,
    /// The FRI batching challenge (the PCS's `alpha`).
    pub fri_alpha: EF,
    /// One folding challenge per commit round.
    pub fri_betas: Vec<EF>,
    /// The low `query_pow_bits` bits drawn after the query PoW witness (zero when it passes).
    pub query_pow_bits: usize,
    /// The query indices, each `index_bits` bits.
    pub index_bits: usize,
    pub query_indices: Vec<usize>,
}

impl TranscriptValues {
    /// Cut a verifier's log into its challenges. `standalone`: the batch drew its own lookup
    /// pair. `rounds`: the proof's FRI commit rounds. `num_queries`: the configured count.
    pub fn from_log(
        log: &[Event],
        standalone: bool,
        rounds: usize,
        num_queries: usize,
    ) -> Result<Self, String> {
        // Base samples not consumed by a bit draw, and the bit draws, in order.
        let mut plain = Vec::new();
        let mut bit_draws = Vec::new();
        for (i, event) in log.iter().enumerate() {
            match *event {
                Event::Observe(_) => {}
                Event::Sample(value) => {
                    let feeds_bits = matches!(log.get(i + 1), Some(Event::SampleBits { .. }));
                    if !feeds_bits {
                        if !bit_draws.is_empty() {
                            return Err(format!("an extension draw after a bit draw (event {i})"));
                        }
                        plain.push(value);
                    }
                }
                Event::SampleBits { bits, value } => bit_draws.push((bits, value)),
            }
        }
        let d = <EF as BasedVectorSpace<F>>::DIMENSION;
        let expected = usize::from(standalone) * 2 + 3 + rounds;
        if plain.len() != expected * d {
            return Err(format!(
                "{} base samples outside bit draws, expected {} ({expected} extension draws)",
                plain.len(),
                expected * d
            ));
        }
        let mut ext = plain
            .chunks_exact(d)
            .map(|c| EF::from_basis_coefficients_slice(c).expect("DIMENSION coefficients"));
        let mut next = || ext.next().expect("counted above");
        let lookup_pair = standalone.then(|| (next(), next()));
        let constraint_challenge = next();
        let zeta = next();
        let fri_alpha = next();
        let fri_betas = (0..rounds).map(|_| next()).collect();
        let Some((&(query_pow_bits, pow_value), indices)) = bit_draws.split_first() else {
            return Err("no query PoW draw".into());
        };
        if pow_value != 0 {
            return Err(format!("query PoW draw is {pow_value}, not 0"));
        }
        if indices.len() != num_queries {
            return Err(format!(
                "{} query indices, expected {num_queries}",
                indices.len()
            ));
        }
        let index_bits = indices[0].0;
        if indices.iter().any(|&(bits, _)| bits != index_bits) {
            return Err("query indices of different bit lengths".into());
        }
        Ok(Self {
            lookup_pair,
            constraint_challenge,
            zeta,
            fri_alpha,
            fri_betas,
            query_pow_bits,
            index_bits,
            query_indices: indices.iter().map(|&(_, v)| v).collect(),
        })
    }
}

/// One shard's golden values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardGolden {
    pub id_start: u32,
    pub id_end: u32,
    /// `H(binding)` (lrup-backend-p3 `binding_tree`).
    pub binding_digest: Digest,
    pub terminal_sum: EF,
    pub transcript: TranscriptValues,
}

/// What a fixture's golden vectors cover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GoldenKind {
    /// A standalone batch proof (`hole7.mono.cert`): no binding, `B` or shared pair.
    Mono(TranscriptValues),
    /// A sharded certificate.
    Sharded {
        /// `B`, the binding tree's root.
        bindings_root: Digest,
        /// The shared pair, squeezed from `"SHRD" | K | B`.
        alpha: EF,
        beta: EF,
        shards: Vec<ShardGolden>,
    },
}

/// A fixture's golden transcript vectors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Golden {
    pub fixture: Hole7,
    pub fixture_len: usize,
    pub fixture_digest: Digest,
    pub kind: GoldenKind,
}

/// The FRI query count of lrup's inner config.
const NUM_QUERIES: usize = crate::config::FriParams::LRUP_INNER.num_queries;

/// A Poseidon2 digest of a file's bytes: `MyHash` over `[len, 7-byte little-endian limbs...]`.
/// Detects any change to a fixture (it is not a security boundary).
pub fn fixture_digest(bytes: &[u8]) -> Digest {
    let hash = MyHash::new(poseidon_perm());
    let limbs = bytes.chunks(7).map(|chunk| {
        let mut word = [0u8; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        F::from_u64(u64::from_le_bytes(word))
    });
    hash.hash_iter(std::iter::once(F::from_usize(bytes.len())).chain(limbs))
}

/// Run the native verifier on `fixture` with the logging challenger, and collect its golden
/// vectors.
pub fn record(fixture: Hole7) -> Result<Golden, String> {
    let bytes = std::fs::read(fixture.path()).map_err(|e| format!("{fixture:?}: {e}"))?;
    let cert = fixture.load().map_err(|e| e.to_string())?;
    let id_end = cert.id_end().ok_or("no id_end")?;
    let input = hole7_input(id_end).map_err(|e| e.to_string())?;
    let kind = match fixture {
        Hole7::Mono => GoldenKind::Mono(record_mono(
            &input,
            cert.into_mono().ok_or("not monolithic")?,
        )?),
        Hole7::K2 | Hole7::K5 => record_sharded(&input, cert.into_sharded().ok_or("not sharded")?)?,
    };
    Ok(Golden {
        fixture,
        fixture_len: bytes.len(),
        fixture_digest: fixture_digest(&bytes),
        kind,
    })
}

fn record_mono(
    input: &VerifierInput,
    cert: lrup_backend_p3::Certificate,
) -> Result<TranscriptValues, String> {
    lrup_backend_p3::verify(input, &cert).map_err(|e| format!("lrup rejects: {e:?}"))?;
    let st = MonoStatement::new(input);
    let common = tap_common(st.common(&cert.batch_proof.degree_bits));
    let proof = tap_proof(cert.batch_proof);
    let (config, tap) = tap_config();
    tap.take_log();
    verify_batch(&config, &st.airs, &proof, &st.public_values, &common)
        .map_err(|e| format!("tapped native verifier rejects: {e:?}"))?;
    TranscriptValues::from_log(
        &tap.take_log(),
        true,
        proof.opening_proof.commit_phase_commits.len(),
        NUM_QUERIES,
    )
}

fn record_sharded(input: &VerifierInput, cert: ShardedCertificate) -> Result<GoldenKind, String> {
    let input_id_start = input.id_start as usize - input.clauses.len();
    let reference = verify_sharded_parts(&input.clauses, input_id_start, &cert)
        .map_err(|e| format!("lrup rejects: {e:?}"))?;
    let statements = shard_statements(input, &cert).map_err(|e| format!("{e:?}"))?;
    let layout = crate::statement::statement_bus_layout(input).map_err(|e| e.to_string())?;
    let shared = p3_batch_stark::SharedLookupChallenges {
        alpha: reference.alpha,
        beta: reference.beta,
        layout,
    };
    let (config, tap) = tap_config();
    let mut shards = Vec::with_capacity(statements.len());
    for ((st, shard), native) in statements.iter().zip(cert.shards).zip(&reference.shards) {
        let common = tap_common(st.common(&shard.batch_proof.degree_bits));
        let proof = tap_proof(shard.batch_proof);
        tap.take_log();
        let terminal_sum = verify_batch_shared(
            &config,
            &st.airs,
            &proof,
            &st.public_values,
            &common,
            &shared,
        )
        .map_err(|e| format!("tapped native verifier rejects: {e:?}"))?;
        if terminal_sum != native.terminal_sum {
            return Err("tapped terminal sum differs from verify_sharded_parts".into());
        }
        let transcript = TranscriptValues::from_log(
            &tap.take_log(),
            false,
            proof.opening_proof.commit_phase_commits.len(),
            NUM_QUERIES,
        )?;
        shards.push(ShardGolden {
            id_start: st.spec.id_start,
            id_end: st.spec.id_end,
            binding_digest: native.binding_digest,
            terminal_sum,
            transcript,
        });
    }
    Ok(GoldenKind::Sharded {
        bindings_root: reference.bindings_root,
        alpha: reference.alpha,
        beta: reference.beta,
        shards,
    })
}

// ---- text format ----------------------------------------------------------------------------

fn push_f(line: &mut String, values: &[F]) {
    for v in values {
        let _ = write!(line, " {}", v.as_canonical_u64());
    }
}

fn ef_coeffs(value: &EF) -> &[F] {
    value.as_basis_coefficients_slice()
}

fn record_line(out: &mut String, key: &str, values: &[F]) {
    let mut line = key.to_owned();
    push_f(&mut line, values);
    out.push_str(&line);
    out.push('\n');
}

fn transcript_lines(out: &mut String, prefix: &str, t: &TranscriptValues) {
    if let Some((alpha, beta)) = &t.lookup_pair {
        record_line(out, &format!("{prefix}lookup_alpha"), ef_coeffs(alpha));
        record_line(out, &format!("{prefix}lookup_beta"), ef_coeffs(beta));
    }
    record_line(
        out,
        &format!("{prefix}constraint_challenge"),
        ef_coeffs(&t.constraint_challenge),
    );
    record_line(out, &format!("{prefix}zeta"), ef_coeffs(&t.zeta));
    record_line(out, &format!("{prefix}fri_alpha"), ef_coeffs(&t.fri_alpha));
    let _ = writeln!(out, "{prefix}fri_rounds {}", t.fri_betas.len());
    for (i, beta) in t.fri_betas.iter().enumerate() {
        record_line(out, &format!("{prefix}fri_beta.{i}"), ef_coeffs(beta));
    }
    let _ = writeln!(out, "{prefix}query_pow_bits {}", t.query_pow_bits);
    let _ = writeln!(out, "{prefix}index_bits {}", t.index_bits);
    let mut line = format!("{prefix}query_indices");
    for i in &t.query_indices {
        let _ = write!(line, " {i}");
    }
    out.push_str(&line);
    out.push('\n');
}

impl Golden {
    /// The golden file's path for this fixture.
    pub fn path(fixture: Hole7) -> std::path::PathBuf {
        crate::fixtures::dir().join("golden").join(format!(
            "{}.golden",
            fixture.file_name().trim_end_matches(".cert")
        ))
    }

    /// The text encoding (module docs).
    pub fn to_text(&self) -> String {
        let mut out = String::new();
        out.push_str(
            "# lrup-recursion golden transcript vectors, recorded from the native\n\
             # verifier with a logging challenger (src/golden.rs). Field elements are canonical\n\
             # Goldilocks u64s; extension elements are c0 c1 c2 over x^3 = x + 1.\n\
             # Regenerate (only with a new fixture, or a transcript change the pin diff explains):\n\
             #   cargo test --locked --release --test golden -- --ignored regenerate\n",
        );
        let _ = writeln!(out, "format 1");
        let _ = writeln!(out, "fixture {}", self.fixture.file_name());
        let _ = writeln!(out, "fixture_len {}", self.fixture_len);
        record_line(&mut out, "fixture_digest", &self.fixture_digest);
        match &self.kind {
            GoldenKind::Mono(t) => {
                let _ = writeln!(out, "kind mono");
                transcript_lines(&mut out, "", t);
            }
            GoldenKind::Sharded {
                bindings_root,
                alpha,
                beta,
                shards,
            } => {
                let _ = writeln!(out, "kind sharded");
                let _ = writeln!(out, "shards {}", shards.len());
                record_line(&mut out, "bindings_root", bindings_root);
                record_line(&mut out, "alpha", ef_coeffs(alpha));
                record_line(&mut out, "beta", ef_coeffs(beta));
                for (i, s) in shards.iter().enumerate() {
                    let p = format!("shard.{i}.");
                    let _ = writeln!(out, "{p}ids {} {}", s.id_start, s.id_end);
                    record_line(&mut out, &format!("{p}binding_digest"), &s.binding_digest);
                    record_line(
                        &mut out,
                        &format!("{p}terminal_sum"),
                        ef_coeffs(&s.terminal_sum),
                    );
                    transcript_lines(&mut out, &p, &s.transcript);
                }
            }
        }
        out
    }
}

/// A parsed golden file: its records in order, comments dropped.
pub struct GoldenFile {
    pub records: Vec<(String, Vec<u64>)>,
}

impl GoldenFile {
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut records = Vec::new();
        for (n, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut words = line.split_whitespace();
            let key = words.next().expect("non-empty").to_owned();
            let values = if key == "fixture" || key == "kind" {
                // One word, kept as its bytes' length-free form below.
                Vec::new()
            } else {
                words
                    .map(|w| w.parse::<u64>().map_err(|e| format!("line {}: {e}", n + 1)))
                    .collect::<Result<_, _>>()?
            };
            records.push((key, values));
        }
        Ok(Self { records })
    }

    pub fn get(&self, key: &str) -> Option<&[u64]> {
        self.records
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.as_slice())
    }

    /// A digest record.
    pub fn digest(&self, key: &str) -> Option<Digest> {
        let values = self.get(key)?;
        (values.len() == DIGEST).then(|| core::array::from_fn(|i| F::from_u64(values[i])))
    }

    /// An extension-element record.
    pub fn ext(&self, key: &str) -> Option<Challenge> {
        let values = self.get(key)?;
        let coeffs: Vec<F> = values.iter().map(|&v| F::from_u64(v)).collect();
        EF::from_basis_coefficients_slice(&coeffs)
    }
}
