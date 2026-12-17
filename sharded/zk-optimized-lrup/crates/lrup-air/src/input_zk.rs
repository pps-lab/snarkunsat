//! T_input of the ZK private-formula variant.
//!
//! In ZK mode the formula is private. T_input's skeleton — the formula — is
//! not a public preprocessed trace that the verifier rebuilds from the
//! CNF (spec v4.1): the prover commits it with the hiding PCS (the committed
//! preprocessed round of the vendored fork), and the root, `com_F`, is the
//! statement. The verifier never sees the clauses, so the skeleton's
//! well-formedness, which the non-ZK verifier's own parse guarantees, is
//! proved in-circuit by the constraints below (I1'–I8'), and the first
//! derived id `n + 1` is bound to the line tables through the ANCHOR bus
//! ([`crate::anchor`]) instead of a public clause count.
//!
//! **Skeleton** (committed, 7 columns): `id, pos, lit, is_last, is_real,
//! inv, is_final`. Real rows are the literals of clauses `1..=n` in order,
//! `pos` from 1 within a clause, `is_last` on a clause's last literal,
//! `inv = lit^{-1}` (the field inverse), `is_final` on the last real row
//! only. Pad rows (at least one: the last row is
//! reserved) are all zero. **Main** (1 column): `use`, as in spec v4.1.
//!
//! **Constraints** (all degree ≤ 2; transition rows unless stated):
//!
//! | label | constraint | degree |
//! |---|---|---|
//! | I1' | `is_last`, `is_real`, `is_final` boolean (every row) | 2 |
//! | I2' | first row: `id = 1`, `pos = 1`, `is_real = 1` | 2 |
//! | I3' | `is_real' · (id' − id − is_last) = 0` | 2 |
//! | I4' | `(1 − is_last) · (pos' − pos − is_real') = 0`, `is_last · (pos' − is_real') = 0` | 2 |
//! | I5' | `(1 − is_real) · is_real' = 0`; every row `(1 − is_real) · x = 0`, `x ∈ {id, pos, lit, is_last, inv, use}` | 2 |
//! | I6' | `(is_real − is_real') · (1 − is_last) = 0`; last row `is_real = 0` | 2 |
//! | I7' | `is_final − (is_real − is_real') = 0`; every row `(1 − is_real) · is_final = 0` | 1, 2 |
//! | I8' | every row `lit · inv − is_real = 0` | 2 |
//!
//! Interactions (current row only): COPY provide `(id, pos, lit, is_last)`
//! with multiplicity `use` (spec v4.1, unchanged); ANCHOR provide `(id + 1)`
//! with multiplicity `3 · is_final`. (T_input has no RANGE lookup: I8' is a
//! local nonzero check.)
//!
//! **Degree-2 forms of the `pos` ramp (I4').** The intended ramp, gated by
//! the next row being real, is
//! `is_real' · (1 − is_last) · (pos' − pos − 1) = 0` and
//! `is_real' · is_last · (pos' − 1) = 0`, both degree 3. On every trace that
//! satisfies I1', I5' and I6', the emitted forms have the same zeros:
//!
//! - Second form: I5' on the next row gives `(1 − is_real') · pos' = 0`,
//!   i.e. `pos' = is_real' · pos'`, so
//!   `is_real' · is_last · (pos' − 1) = is_last · (is_real' · pos' − is_real')
//!   = is_last · (pos' − is_real')` identically.
//! - First form: the difference is
//!   `(1 − is_last)(pos' − pos − is_real') − is_real'(1 − is_last)(pos' − pos − 1)
//!   = (1 − is_last)(1 − is_real') pos' − (1 − is_last)(1 − is_real') pos`.
//!   The first term is 0 by I5' on the next row. The second is 0 by cases
//!   on the booleans: `is_real' = 1` kills it; `is_real = 0` gives `pos = 0`
//!   (I5'); `is_real = 1, is_real' = 0` gives `is_last = 1` (I6').
//!
//! So the emitted system accepts exactly the traces the degree-3 system
//! (plus I1', I5', I6') accepts. With I2', I5', I6' (non-increasing
//! `is_real` from 1 at row 0 to 0 at row `N − 1`) the real rows are a
//! prefix `0..r`, `1 ≤ r < N`; on it I3' and I4' are the spec-v4.1 ramp
//! (D1/D2's form): ids `1, 2, …, n` consecutive, `pos` from 1 within each
//! clause, every clause non-empty and closed by `is_last` (I6' at the
//! real→pad step). I7' puts `is_final = 1` exactly on row `r − 1` (the only
//! transition where `is_real` drops; row `N − 1` is pad), whose `id = n`.
//!
//! **Nonzero literals (I8').** On a real row `lit · inv = 1`, so
//! `lit ≠ 0`; that is all soundness needs of a literal (a literal and its
//! negation are distinct field elements iff it is nonzero). On a pad row
//! `lit = 0` (I5') and I8' reads `0 = 0`; I5' zeroes `inv` there, so the
//! skeleton stays canonical (on real rows `inv` is determined by `lit`).
//! There is no bound on the variable index: DIMACS literals (`i32`) are
//! encoded as `v` / `p − v`, all nonzero and pairwise distinct since
//! `2^31 < p / 2`.
//!
//! **ANCHOR.** The only provide is `3 × (n + 1)` on row `r − 1`; T_derived,
//! T_hint and T_conflict of the shard holding T_input each consume their
//! row-0 id once ([`crate::anchor::Anchor::Bus`]), so all three start at
//! `n + 1`: derived ids never shadow input clause ids `1..=n`.

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{InteractionBuilder, LookupBus};
use p3_matrix::dense::RowMajorMatrix;

use crate::anchor::ANCHOR_BUS;

const COPY_BUS: LookupBus<'static> = LookupBus::new("copy");

/// Column indices of the committed skeleton (preprocessed) and the main trace.
pub mod cols {
    pub const ID: usize = 0;
    pub const POS: usize = 1;
    pub const LIT: usize = 2;
    pub const IS_LAST: usize = 3;
    pub const IS_REAL: usize = 4;
    pub const INV: usize = 5;
    pub const IS_FINAL: usize = 6;

    pub const PREPROCESSED_WIDTH: usize = 7;

    pub const USE: usize = 0;

    pub const MAIN_WIDTH: usize = 1;
}

/// The committed skeleton of `clauses` (ids `1..=n`) at `height` rows.
///
/// # Panics
///
/// On an empty formula or clause, a zero literal, or a `height` that is not
/// a power of two greater than the literal count (the last row must be
/// padding).
pub fn skeleton<F: Field>(clauses: &[Vec<i32>], height: usize) -> RowMajorMatrix<F> {
    assert!(!clauses.is_empty(), "the formula has no clauses");
    let rows: usize = clauses.iter().map(Vec::len).sum();
    assert!(
        height.is_power_of_two() && height > rows,
        "T_input height {height} must be a power of two above the {rows} literals (reserved pad row)"
    );
    let width = cols::PREPROCESSED_WIDTH;
    let mut v = Vec::with_capacity(height * width);
    let mut r = 0;
    for (i, clause) in clauses.iter().enumerate() {
        assert!(!clause.is_empty(), "input clause {} is empty", i + 1);
        for (j, &lit) in clause.iter().enumerate() {
            assert!(lit != 0, "input clause {}: literal 0", i + 1);
            r += 1;
            let mag = F::from_u32(lit.unsigned_abs());
            let lit_f = if lit > 0 { mag } else { -mag };
            v.extend([
                F::from_usize(i + 1),
                F::from_usize(j + 1),
                lit_f,
                F::from_bool(j + 1 == clause.len()),
                F::ONE,
                lit_f.inverse(),
                F::from_bool(r == rows),
            ]);
        }
    }
    v.resize(height * width, F::ZERO);
    RowMajorMatrix::new(v, width)
}

/// ZK T_input (module docs). The prover's instance carries the clauses (its
/// preprocessed trace is the skeleton, committed in the committed round);
/// the verifier's carries only the height (`clauses = None`, no
/// preprocessed trace: it never sees the formula).
#[derive(Clone)]
pub struct ZkInputAir {
    /// The formula, ids `1..=n` (prover only).
    pub clauses: Option<Vec<Vec<i32>>>,
    /// Committed height: a power of two above the literal count.
    pub height: usize,
}

impl<F: Field> BaseAir<F> for ZkInputAir {
    fn width(&self) -> usize {
        cols::MAIN_WIDTH
    }

    fn preprocessed_width(&self) -> usize {
        cols::PREPROCESSED_WIDTH
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        self.clauses.as_ref().map(|c| skeleton(c, self.height))
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for ZkInputAir {
    fn eval(&self, builder: &mut AB) {
        let preprocessed = builder.preprocessed().clone();
        let p = preprocessed.current_slice();
        let pn = preprocessed.next_slice();
        let main = builder.main();
        let use_val = main.current_slice()[cols::USE];

        let id = p[cols::ID];
        let pos = p[cols::POS];
        let lit = p[cols::LIT];
        let is_last = p[cols::IS_LAST];
        let is_real = p[cols::IS_REAL];
        let inv = p[cols::INV];
        let is_final = p[cols::IS_FINAL];
        let id_next = pn[cols::ID];
        let pos_next = pn[cols::POS];
        let is_real_next = pn[cols::IS_REAL];

        let one = AB::Expr::ONE;
        let pad: AB::Expr = one.clone() - is_real.into();

        // (I1') booleans
        builder.assert_bools([is_last, is_real, is_final]);

        // (I2') row 0: clause 1, position 1, real
        builder.when_first_row().assert_one(id);
        builder.when_first_row().assert_one(pos);
        builder.when_first_row().assert_one(is_real);

        // (I3') id ramp into a real row
        builder
            .when_transition()
            .assert_zero(is_real_next.into() * (id_next.into() - id.into() - is_last.into()));

        // (I4') pos ramp, degree-2 forms (module docs)
        builder.when_transition().assert_zero(
            (one.clone() - is_last.into()) * (pos_next.into() - pos.into() - is_real_next.into()),
        );
        builder
            .when_transition()
            .assert_zero(is_last.into() * (pos_next.into() - is_real_next.into()));

        // (I5') pad suffix; pad rows zero
        builder
            .when_transition()
            .assert_zero(pad.clone() * is_real_next.into());
        for x in [id, pos, lit, is_last, inv, use_val] {
            builder.assert_zero(pad.clone() * x.into());
        }

        // (I6') real->pad only at a clause end; the last row is padding
        builder
            .when_transition()
            .assert_zero((is_real.into() - is_real_next.into()) * (one.clone() - is_last.into()));
        builder.when_last_row().assert_zero(is_real);

        // (I7') is_final: 1 exactly on the last real row
        builder
            .when_transition()
            .assert_zero(is_final.into() - (is_real.into() - is_real_next.into()));
        builder.assert_zero(pad * is_final.into());

        // (I8') lit · inv = is_real: a real row's literal is nonzero
        builder.assert_zero(lit.into() * inv.into() - is_real.into());

        // --- interactions (current row only) ---

        // COPY: (id, pos, lit, is_last) with multiplicity `use` (spec v4.1).
        COPY_BUS.table_entry(
            builder,
            [id.into(), pos.into(), lit.into(), is_last.into()],
            use_val.into(),
        );

        // ANCHOR: n + 1, three times (T_derived, T_hint, T_conflict).
        ANCHOR_BUS.table_entry(
            builder,
            [id.into() + one],
            is_final.into() * AB::Expr::from_u32(3),
        );
    }
}
