use lrup_core::Lit;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InputRow {
    pub id: u32,
    pub pos: u32,
    pub lit: Lit,
    pub is_last: bool,
    pub use_count: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DerivedRow {
    pub id: u32,
    pub pos: u32,
    pub lit: Lit,
    pub is_last: bool,
    pub use_count: u32,
    pub mult: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HintRow {
    pub line: u32,
    pub h: u32,
    pub hidx: u32,
    pub pos: u32,
    pub lit: Lit,
    pub is_unit: bool,
    /// Non-unit rows: unit index of the certifying base row (0 = clause
    /// literal). Unit row: `hidx - 1 - hi`, which may be negative (it is a
    /// field element; `hi` is the high limb of the copy's id gap).
    pub s_u: i64,
    pub seen: u32,
    pub last: bool,
    pub mult: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictRow {
    pub line: u32,
    pub h: u32,
    pub pos: u32,
    pub lit: Lit,
    pub s_u: u32,
    pub last: bool,
    /// High limb of the id gap, meaningful on `last` rows only.
    pub hi: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    pub input_rows: Vec<InputRow>,
    pub derived_rows: Vec<DerivedRow>,
    pub hint_rows: Vec<HintRow>,
    pub conflict_rows: Vec<ConflictRow>,
    /// T_range multiplicities, one per value in `0..2^RANGE_BITS`
    /// (`lrup_air::range::RANGE_ROWS` entries).
    pub range_mults: Vec<u32>,
}
