//! The per-layer soundness ledger (checked as a test by `tests/ledger.rs`).
//!
//! # Target
//!
//! Every proof of a certificate (lrup's shard proofs, every leaf and aggregation-node proof, the
//! root, and with `--zk` the outer hiding wrap) targets [`TARGET_BITS`] = 140 proven bits:
//! 128 bits, plus `log2(N_max)` = [`LOG2_MAX_PROOFS`] = 10 for a plain union bound over at most
//! 2^10 proofs per certificate, plus 2 bits of headroom. The union bound then gives at least
//! 130 bits for the whole certificate. Poseidon2's round numbers are set for 128-bit security, so
//! 128 bits caps the system as a whole either way; a hash break is one global event and does not
//! grow with the number of proofs.
//!
//! # Terms of one proof
//!
//! All formulas are the unique-decoding ones of `p3-security` 0.9.0-rc.2 (spec-v4 §1), over the
//! challenge field `K = F_p[x]/(x^3 - x - 1)`, `|K| = p^3` (just under 2^192). No grinding
//! boosts any term except the query phase.
//!
//! - **FRI queries** (rate `rho = 2^-log_blowup`): each query gives `-log2((1 + rho) / 2)` bits,
//!   so `bits = num_queries * -log2((1 + rho) / 2) + query_pow_bits` ([`Fri::bits`]). This is the
//!   binding term, and must reach [`TARGET_BITS`] on its own.
//!   (`p3-security`'s `alpha_udr` uses `rho+ = (k + max_combo) / n` in place of `rho`, with `k`
//!   the tallest trace. For `k` of at least 2^12 rows, `rho+ <= rho * (1 + 2^-11)`, which costs
//!   under 0.07 bits at every setting here (0.067 for lrup's 285 queries at rate 1/2). Every real
//!   layer's tallest trace is 2^16 rows or more.)
//! - **FRI batching:** `(F - 1) * |D| / |K|`, with `F` the batched (column, point) pairs and `|D|`
//!   the largest LDE domain.
//! - **FRI folding:** `(2^max_log_arity - 1) * (|D| + 1) / |K|` per round, bounded by its first
//!   round, over `ceil((log2 |D| - log_final_poly_len) / max_log_arity)` rounds.
//! - **DEEP/ALI:** per table of height `k`, `max(d * (k + c' - 1) + (k - 1), (c + 1) * k + c' - 1)
//!   / |K|` with `d` the maximum constraint degree, `c` the quotient chunks and `c' = 2` opening
//!   points; summed over the tables. `d` is bounded by `c + 1` (the prover takes
//!   `c = next_power_of_two(d - 1)` chunks), which is what the ledger uses.
//! - **LogUp:** `N * (W + 2) / |K|`, with `N` the total LogUp messages of one argument and `W`
//!   the widest message tuple. lrup's shard proofs share one `(alpha, beta)` over every shard, so
//!   for them `N` counts all shards of the largest certificate.
//!
//! Each must stay at or below [`FIELD_TERM_MAX_LOG2`] = 2^-148, and the sum of all of a proof's
//! terms at or below 2^-140.
//!
//! # Largest shapes
//!
//! Every term above except LogUp grows only with the LDE size, and [`ShapeBound`] takes the
//! largest LDE this field can commit: `|D| = 2^32` (Goldilocks' two-adicity), so the bound holds
//! for any trace height. The other inputs are per circuit and do not depend on heights (tables,
//! batched openings, quotient chunks, lookup messages per row, message width); their bounds are
//! checked against real proofs: lrup's against the hole7 fixtures (`tests/ledger.rs`), the
//! recursion layers' against every leaf, node and root proof of the K = 2 and K = 5 trees
//! (`tests/aggregation.rs`), the outer wrap's against its K = 2 and K = 5 proofs
//! (`tests/outer_zk.rs`). The inner LogUp count is the scale target, a 2^35-row `T_hint`:
//! `N` about 2^38 messages over all shards (spec-v4 §1).

use p3_batch_stark::{BatchProof, CommonData};
use p3_circuit_prover::config::GoldilocksD3W12ZkParams;
use p3_uni_stark::StarkGenericConfig;

use crate::config::FriParams;

/// Per-proof target in bits: 128 + [`LOG2_MAX_PROOFS`] + 2 bits of headroom.
pub const TARGET_BITS: f64 = 140.0;
/// The system-wide target: Poseidon2's design security.
pub const SYSTEM_BITS: f64 = 128.0;
/// `log2(N_max)`: at most 2^10 proofs (shards, leaves, nodes, root, wrap) in one certificate.
pub const LOG2_MAX_PROOFS: u32 = 10;
/// Each field-size term must be at most 2^-148.
pub const FIELD_TERM_MAX_LOG2: f64 = -148.0;
/// Goldilocks' two-adicity: the largest LDE domain is 2^32.
pub const MAX_LOG_LDE: usize = 32;
/// Opening points per committed polynomial (`zeta`, `zeta * g`).
pub const OPENING_POINTS: usize = 2;

/// `log2 |K|` for `K = F_p[x]/(x^3 - x - 1)`, `p = 2^64 - 2^32 + 1`.
pub fn log2_challenge_field() -> f64 {
    let p = 18_446_744_069_414_584_321_u64 as f64;
    3.0 * p.log2()
}

/// The FRI parameters that enter the ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fri {
    pub log_blowup: usize,
    pub num_queries: usize,
    pub query_pow_bits: usize,
    pub max_log_arity: usize,
    pub log_final_poly_len: usize,
}

impl Fri {
    pub const fn from_params(p: FriParams) -> Self {
        Self {
            log_blowup: p.log_blowup,
            num_queries: p.num_queries,
            query_pow_bits: p.query_pow_bits,
            max_log_arity: p.max_log_arity,
            log_final_poly_len: p.log_final_poly_len,
        }
    }

    /// The outer hiding wrap. Hiding does not change the rate: the hiding PCS doubles each
    /// committed degree bound and applies the blowup to that (the fork's `outer_wrap` docs).
    pub const fn from_zk(p: GoldilocksD3W12ZkParams) -> Self {
        Self {
            log_blowup: p.log_blowup,
            num_queries: p.num_queries,
            query_pow_bits: p.query_pow_bits,
            max_log_arity: p.max_log_arity,
            log_final_poly_len: 0,
        }
    }

    /// Proven bits per query under unique decoding: `-log2((1 + rho) / 2)`.
    pub fn bits_per_query(&self) -> f64 {
        let rho = 0.5f64.powi(self.log_blowup as i32);
        -((1.0 + rho) / 2.0).log2()
    }

    /// Proven FRI bits: queries times bits per query, plus the query proof of work.
    pub fn bits(&self) -> f64 {
        (self.num_queries as f64).mul_add(self.bits_per_query(), self.query_pow_bits as f64)
    }
}

/// How many LogUp messages one argument of a layer covers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum LookupBound {
    /// A fixed total, `2^log2_messages` (lrup: one argument over every shard).
    Total { log2_messages: f64 },
    /// At most this many messages per row, summed over the tables; every table at the largest
    /// height.
    PerRow { messages_per_row: usize },
}

/// The largest shape of a layer's proofs (see the module docs).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ShapeBound {
    /// `log2 |D|` of the largest LDE.
    pub log_lde: usize,
    pub tables: usize,
    /// Batched (column, point) pairs, `F`.
    pub batched_openings: usize,
    /// Quotient chunks per table, `c`; the constraint degree is at most `c + 1`.
    pub quotient_chunks: usize,
    pub lookup: LookupBound,
    /// Widest LogUp message tuple, `W`.
    pub message_width: usize,
}

impl ShapeBound {
    /// lrup's shard proofs (spec-v4 §1): five tables; 78 base-equivalent columns at both points
    /// plus two quotient chunks of 3 base columns per table at `zeta` (F = 186); degree 3; COPY's
    /// 4-tuple is the widest message; 2^38 messages over all shards.
    pub const LRUP_INNER: Self = Self {
        log_lde: MAX_LOG_LDE,
        tables: 5,
        batched_openings: 186,
        quotient_chunks: 2,
        lookup: LookupBound::Total {
            log2_messages: 38.0,
        },
        message_width: 4,
    };

    /// Every recursion circuit (leaf, node, root) at either recursion preset. `tests/aggregation.rs`
    /// checks every leaf, node and root proof of the K = 1, 2 and 5 trees against this bound.
    /// Measured (both presets): 6 tables (Const, Public, ALU, the shared Poseidon2
    /// table, recompose, Statement), at most 1,200 batched openings, 2 quotient chunks, at most 57
    /// LogUp messages per row, 4-element messages.
    pub const RECURSION: Self = Self {
        log_lde: MAX_LOG_LDE,
        tables: 8,
        batched_openings: 2048,
        quotient_chunks: 8,
        lookup: LookupBound::PerRow {
            messages_per_row: 64,
        },
        message_width: 4,
    };
}

impl ShapeBound {
    /// The outer hiding wrap's circuit ([`crate::outer_zk`]): it verifies one root proof with the
    /// recursion layers' tables. Hiding adds each private matrix's random-codeword openings and
    /// the randomization polynomial's (counted by [`ProofShape::of_wrap`]) and may double the
    /// quotient chunks. `tests/outer_zk.rs` checks every wrap proof (K = 2 and K = 5) against
    /// this bound. Measured (K = 2 and K = 5 alike, `OuterZkConfig::PRODUCTION`): 6
    /// tables, 1,304 batched openings (random codewords included), 8 quotient chunks, 40 LogUp
    /// messages per row, 4-element messages, largest LDE 2^20. Margins: openings x1.57, chunks x2.
    pub const OUTER_WRAP: Self = Self {
        log_lde: MAX_LOG_LDE,
        tables: 8,
        batched_openings: 2048,
        quotient_chunks: 16,
        lookup: LookupBound::PerRow {
            messages_per_row: 64,
        },
        message_width: 4,
    };
}

/// One layer's field-size terms, as `log2` of each error.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FieldTerms {
    pub batching: f64,
    pub folding: f64,
    pub deep_ali: f64,
    pub logup: f64,
}

impl FieldTerms {
    pub fn at(fri: &Fri, shape: &ShapeBound) -> Self {
        let log_k_field = log2_challenge_field();
        let lde = 2f64.powi(shape.log_lde as i32);
        let batching = ((shape.batched_openings - 1) as f64).log2() + shape.log_lde as f64;
        let rounds = (shape.log_lde - fri.log_final_poly_len).div_ceil(fri.max_log_arity);
        let arity = (1usize << fri.max_log_arity) - 1;
        let folding = ((rounds * arity) as f64 * (lde + 1.0)).log2();
        // The tallest trace this LDE holds; a hiding trace of height N is a degree-2N polynomial,
        // so at most half this height, which the bound covers.
        let k = 2f64.powi((shape.log_lde - fri.log_blowup) as i32);
        let c = shape.quotient_chunks as f64;
        let d = c + 1.0;
        let points = OPENING_POINTS as f64;
        let factor = d
            .mul_add(k + points - 1.0, k - 1.0)
            .max((c + 1.0).mul_add(k, points - 1.0));
        let deep_ali = (shape.tables as f64 * factor).log2();
        let log_messages = match shape.lookup {
            LookupBound::Total { log2_messages } => log2_messages,
            LookupBound::PerRow { messages_per_row } => (messages_per_row as f64 * k).log2(),
        };
        let logup = log_messages + ((shape.message_width + 2) as f64).log2();
        Self {
            batching: batching - log_k_field,
            folding: folding - log_k_field,
            deep_ali: deep_ali - log_k_field,
            logup: logup - log_k_field,
        }
    }

    pub fn iter(&self) -> [(&'static str, f64); 4] {
        [
            ("FRI batching", self.batching),
            ("FRI folding", self.folding),
            ("DEEP/ALI", self.deep_ali),
            ("LogUp", self.logup),
        ]
    }
}

/// One configured layer.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Layer {
    pub name: &'static str,
    pub fri: Fri,
    pub shape: ShapeBound,
}

impl Layer {
    pub fn field_terms(&self) -> FieldTerms {
        FieldTerms::at(&self.fri, &self.shape)
    }

    /// `log2` of the whole per-proof error: the FRI query term plus every field term.
    pub fn error_log2(&self) -> f64 {
        let total: f64 = std::iter::once(-self.fri.bits())
            .chain(self.field_terms().iter().map(|(_, t)| t))
            .map(|t| 2f64.powf(t))
            .sum();
        total.log2()
    }
}

/// Every configured layer: lrup's shard proofs, each recursion preset, the outer hiding wrap.
pub fn layers() -> Vec<Layer> {
    let mut layers = vec![Layer {
        name: "lrup shard proofs",
        fri: Fri::from_params(FriParams::LRUP_INNER),
        shape: ShapeBound::LRUP_INNER,
    }];
    layers.extend(FriParams::RECURSION_PRESETS.iter().map(|(name, p)| Layer {
        name,
        fri: Fri::from_params(*p),
        shape: ShapeBound::RECURSION,
    }));
    layers.push(Layer {
        name: "outer hiding wrap",
        fri: Fri::from_zk(crate::outer_zk::OuterZkConfig::PRODUCTION.params()),
        shape: ShapeBound::OUTER_WRAP,
    });
    layers
}

/// The height-independent shape of one real proof, to check against a [`ShapeBound`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofShape {
    pub tables: usize,
    pub batched_openings: usize,
    pub quotient_chunks: usize,
    pub messages_per_row: usize,
    pub message_width: usize,
    /// `log2` of the largest LDE in this proof.
    pub log_lde: usize,
}

impl ProofShape {
    /// Count from the proof's opened values (each base column opened at a point is one batched
    /// pair, extension columns counted at their base width) and the AIRs' lookups.
    pub fn of<SC: StarkGenericConfig>(
        proof: &BatchProof<SC>,
        common: &CommonData<SC>,
        log_blowup: usize,
    ) -> Self {
        let batched_openings = proof
            .opened_values
            .instances
            .iter()
            .map(|inst| {
                let base = &inst.base_opened_values;
                base.trace_local.len()
                    + base.trace_next.as_ref().map_or(0, Vec::len)
                    + base.preprocessed_local().map_or(0, <[_]>::len)
                    + base.preprocessed_next().map_or(0, <[_]>::len)
                    + base.quotient_chunks.iter().map(Vec::len).sum::<usize>()
                    + base.random.as_ref().map_or(0, Vec::len)
                    + inst.permutation_local.len()
                    + inst.permutation_next.len()
            })
            .sum();
        let quotient_chunks = proof
            .opened_values
            .instances
            .iter()
            .map(|inst| inst.base_opened_values.quotient_chunks.len())
            .max()
            .unwrap_or(0);
        let messages_per_row = common
            .lookups
            .iter()
            .flat_map(|lookups| lookups.iter())
            .map(|l| l.elements.len())
            .sum();
        let message_width = common
            .lookups
            .iter()
            .flat_map(|lookups| lookups.iter())
            .flat_map(|l| l.elements.iter().map(Vec::len))
            .max()
            .unwrap_or(0);
        Self {
            tables: proof.opened_values.instances.len(),
            batched_openings,
            quotient_chunks,
            messages_per_row,
            message_width,
            log_lde: proof.degree_bits.iter().max().copied().unwrap_or(0) + log_blowup,
        }
    }

    /// [`Self::of`] for a wrap proof: the random codewords' openings (each private matrix's three
    /// random columns at each of its points) are batched by FRI too.
    pub fn of_wrap(proof: &crate::outer_zk::WrapProof, log_blowup: usize) -> Self {
        let mut shape = Self::of(&proof.proof, &proof.stark_common, log_blowup);
        shape.batched_openings += proof
            .proof
            .opening_proof
            .0
            .iter()
            .flatten()
            .flatten()
            .map(Vec::len)
            .sum::<usize>();
        shape
    }

    /// Whether this proof lies within `bound`. A total LogUp count is the scale target
    /// and is not checked here.
    pub fn check_within(&self, bound: &ShapeBound) -> Result<(), String> {
        let mut over = Vec::new();
        let mut check = |name: &str, got: usize, max: usize| {
            if got > max {
                over.push(format!("{name} {got} > {max}"));
            }
        };
        check("log2 LDE", self.log_lde, bound.log_lde);
        check("tables", self.tables, bound.tables);
        check(
            "batched openings",
            self.batched_openings,
            bound.batched_openings,
        );
        check(
            "quotient chunks",
            self.quotient_chunks,
            bound.quotient_chunks,
        );
        if let LookupBound::PerRow { messages_per_row } = bound.lookup {
            check(
                "LogUp messages per row",
                self.messages_per_row,
                messages_per_row,
            );
        }
        check(
            "LogUp message width",
            self.message_width,
            bound.message_width,
        );
        if over.is_empty() {
            Ok(())
        } else {
            Err(over.join(", "))
        }
    }
}
