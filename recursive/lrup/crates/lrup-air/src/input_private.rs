//! T_input for a **private formula** (the recursion's `--zk` mode).
//!
//! [`crate::input::InputAir`] is a public preprocessed table with no local
//! constraints: sound only because the verifier rebuilds it from the public
//! CNF. In private mode no verifier sees the CNF, only the batch's
//! preprocessed commitment, so the skeleton must prove its own
//! well-formedness. This table is a separate definition; the public one is
//! unchanged.
//!
//! Follows `ZkInputAir` of `sharded/zk-optimized-lrup` (`lrup-air/src/input_zk.rs`,
//! constraints I1'–I8') with one deliberate change: there is no ANCHOR bus. The table declares one public value `n` (the input clause
//! count) and binds it with `is_final · (id − n) = 0` on every row, so the
//! consumer of `n` (the recursion's leaf circuit) can check that derived ids
//! start at `n + 1`.
//!
//! A second deliberate change: literals are not range-checked. Soundness
//! needs only that no real literal is 0 (a literal and its negation are
//! distinct field elements iff it is nonzero), not a bound on the variable
//! index, so I8' is a nonzero check through an inverse column and T_input has
//! no RANGE lookup. Variable indices may use the whole `i32` range.
//!
//! **Skeleton** (preprocessed, 7 columns): `id, pos, lit, is_last, is_real,
//! inv, is_final`. Real rows are the literals of clauses `1..=n` in order,
//! `pos` from 1 within a clause, `is_last` on a clause's last literal,
//! `inv = lit⁻¹`, `is_final` on the last real row only. Pad rows (at least
//! one: the last row is reserved) are all zero. **Main** (1 column): `use`,
//! the COPY multiplicity.
//!
//! **Constraints** (transition rows unless stated; `x'` is the next row):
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
//! | N   | every row `is_final · (id − n) = 0`, `n` the public value | 2 |
//!
//! Interactions (current row only): COPY provide `(id, pos, lit, is_last)`
//! with multiplicity `use` (the bus and tuple of `InputAir`). Nothing else.
//!
//! **Well-formedness.** I2', I5', I6' make `is_real` a prefix `0..r` with
//! `1 ≤ r < N` (row 0 real, non-increasing, last row pad). On it I3'/I4' are
//! the derived-table ramp: ids `1, 2, …` consecutive, `pos` from 1 within each
//! clause, every clause non-empty and closed by `is_last` (I6' at the
//! real→pad step). I7' puts `is_final = 1` exactly on row `r − 1`, whose id is
//! the clause count, and N makes that the public `n`. I5' zeroes the pad rows
//! (`inv` included) and I8' fixes `inv = lit⁻¹` on real rows, so the skeleton
//! is canonical: one formula per matrix. The I4' forms are the degree-2
//! forms of `input_zk.rs`, which have the same zeros as the
//! `is_real'`-gated ramp on traces satisfying I1', I5', I6'.
//!
//! **Nonzero literals (I8').** On a real row `lit · inv = 1`, so `lit ≠ 0`;
//! on a pad row `lit = inv = 0` (I5') and I8' reads `0 = 0`.
//!
//! **Next-row openings.** The constraints read `id`, `pos` and `is_real` at
//! the next row. The default `BaseAir::preprocessed_next_row_columns` (every
//! column) is kept: p3-batch-stark 0.9 only tests that list for emptiness and
//! then opens the whole preprocessed matrix at `zeta_next`, exactly as it
//! already does for `InputAir` and `RangeAir` (which keep the default too).

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{InteractionBuilder, LookupBus};
use p3_matrix::dense::RowMajorMatrix;

const COPY_BUS: LookupBus<'static> = LookupBus::new("copy");

/// Column indices of the skeleton (preprocessed) and the main trace.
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

/// Public values of [`PrivateInputAir`].
pub mod pv {
    /// The number of input clauses `n` (the last input id).
    pub const N: usize = 0;

    pub const NUM: usize = 1;
}

/// Why a formula cannot be laid out as a private T_input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrivateInputError {
    /// The formula has no clauses.
    NoClauses,
    /// Input clause `id` (1-based) is empty.
    EmptyClause { id: usize },
    /// Input clause `id` has a zero literal.
    ZeroLiteral { id: usize },
    /// The requested height or cap is not a power of two.
    NotPowerOfTwo { height: usize },
    /// The requested height or cap is below the height the formula needs.
    TooShort { height: usize, needed: usize },
}

impl std::fmt::Display for PrivateInputError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoClauses => write!(f, "the formula has no clauses"),
            Self::EmptyClause { id } => write!(f, "input clause {id} is empty"),
            Self::ZeroLiteral { id } => write!(f, "input clause {id} has a zero literal"),
            Self::NotPowerOfTwo { height } => {
                write!(f, "private T_input height {height} is not a power of two")
            }
            Self::TooShort { height, needed } => write!(
                f,
                "private T_input height {height} is below the {needed} rows the formula needs"
            ),
        }
    }
}

impl std::error::Error for PrivateInputError {}

/// The private T_input height rule: `(rows + 1).next_power_of_two()` (the
/// `+ 1` reserves the last row as padding), raised to `cap` if given. A cap
/// must be a power of two at least that height.
pub fn private_input_height(rows: usize, cap: Option<usize>) -> Result<usize, PrivateInputError> {
    let needed = (rows + 1).next_power_of_two();
    match cap {
        None => Ok(needed),
        Some(c) => check_height(c, needed),
    }
}

fn check_height(height: usize, needed: usize) -> Result<usize, PrivateInputError> {
    if !height.is_power_of_two() {
        return Err(PrivateInputError::NotPowerOfTwo { height });
    }
    if height < needed {
        return Err(PrivateInputError::TooShort { height, needed });
    }
    Ok(height)
}

/// Check `clauses` (ids `1..=n`) for this mode and return their literal
/// count (T_input's real rows).
pub fn validate_clauses(clauses: &[Vec<i32>]) -> Result<usize, PrivateInputError> {
    if clauses.is_empty() {
        return Err(PrivateInputError::NoClauses);
    }
    let mut rows = 0;
    for (i, clause) in clauses.iter().enumerate() {
        if clause.is_empty() {
            return Err(PrivateInputError::EmptyClause { id: i + 1 });
        }
        if clause.contains(&0) {
            return Err(PrivateInputError::ZeroLiteral { id: i + 1 });
        }
        rows += clause.len();
    }
    Ok(rows)
}

/// The skeleton of `clauses` (ids `1..=n`) at `height` rows. No clauses gives
/// an all-zero matrix (a shape only; it satisfies no instance).
///
/// # Panics
///
/// On clauses [`validate_clauses`] rejects, or a `height` that is not a power
/// of two above the literal count.
pub fn skeleton<F: Field>(clauses: &[Vec<i32>], height: usize) -> RowMajorMatrix<F> {
    let width = cols::PREPROCESSED_WIDTH;
    if clauses.is_empty() {
        assert!(height.is_power_of_two(), "T_input height {height} is not a power of two");
        return RowMajorMatrix::new(vec![F::ZERO; height * width], width);
    }
    let rows = validate_clauses(clauses).unwrap_or_else(|e| panic!("{e}"));
    check_height(height, (rows + 1).next_power_of_two()).unwrap_or_else(|e| panic!("{e}"));
    let mut v = Vec::with_capacity(height * width);
    let mut r = 0;
    for (i, clause) in clauses.iter().enumerate() {
        for (j, &lit) in clause.iter().enumerate() {
            let mag = F::from_u32(lit.unsigned_abs());
            r += 1;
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

/// Private-formula T_input (module docs).
///
/// The prover's instance carries the clauses; a shape-only instance
/// ([`Self::shape`]) carries just the height, for building circuit shapes and
/// verifier metadata. Its preprocessed trace is then all zero, so its
/// preprocessed commitment means nothing and must be replaced by the real one.
#[derive(Clone, Debug)]
pub struct PrivateInputAir {
    clauses: Vec<Vec<i32>>,
    height: usize,
}

impl PrivateInputAir {
    /// The formula `clauses` (ids `1..=n`) at [`private_input_height`].
    pub fn new(clauses: Vec<Vec<i32>>, cap: Option<usize>) -> Result<Self, PrivateInputError> {
        let rows = validate_clauses(&clauses)?;
        let height = private_input_height(rows, cap)?;
        Ok(Self { clauses, height })
    }

    /// The formula `clauses` at exactly `height` rows: a power of two at
    /// least [`private_input_height`]`(rows, None)`.
    pub fn with_height(clauses: Vec<Vec<i32>>, height: usize) -> Result<Self, PrivateInputError> {
        let rows = validate_clauses(&clauses)?;
        check_height(height, (rows + 1).next_power_of_two())?;
        Ok(Self { clauses, height })
    }

    /// A clause-less instance of `height` rows (a power of two): the shape
    /// only.
    ///
    /// # Panics
    ///
    /// When `height` is not a power of two.
    pub fn shape(height: usize) -> Self {
        assert!(height.is_power_of_two(), "T_input height {height} is not a power of two");
        Self { clauses: Vec::new(), height }
    }

    /// The formula (empty for a shape-only instance).
    pub fn clauses(&self) -> &[Vec<i32>] {
        &self.clauses
    }

    /// `n`, the public value (0 for a shape-only instance).
    pub fn num_clauses(&self) -> usize {
        self.clauses.len()
    }

    /// Rows of the skeleton and of the main trace: a power of two.
    pub fn height(&self) -> usize {
        self.height
    }
}

impl<F: Field> BaseAir<F> for PrivateInputAir {
    fn width(&self) -> usize {
        cols::MAIN_WIDTH
    }

    fn preprocessed_width(&self) -> usize {
        cols::PREPROCESSED_WIDTH
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        Some(skeleton(&self.clauses, self.height))
    }

    fn num_public_values(&self) -> usize {
        pv::NUM
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for PrivateInputAir {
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

        let n: AB::Expr = builder.public_values()[pv::N].into();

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

        // (I5') pad suffix; pad rows zero (use included)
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

        // (I8') real rows: lit is invertible, i.e. nonzero
        builder.assert_zero(lit.into() * inv.into() - is_real.into());

        // (N) the last real row's id is the public clause count
        builder.assert_zero(is_final.into() * (id.into() - n));

        // --- interactions (current row only) ---

        // COPY: (id, pos, lit, is_last) with multiplicity `use`, as InputAir.
        COPY_BUS.table_entry(
            builder,
            [id.into(), pos.into(), lit.into(), is_last.into()],
            use_val.into(),
        );
    }
}
