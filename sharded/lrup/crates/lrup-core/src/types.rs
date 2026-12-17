pub type Lit = i32;

#[derive(Debug, Clone)]
pub struct ProofHeader {
    pub num_vars: u32,
    pub num_input_clauses: u32,
}

#[derive(Debug, Clone)]
pub struct InputClause {
    pub id: u32,
    pub lits: Vec<Lit>,
}

#[derive(Debug, Clone)]
pub struct VerifierInput {
    // Input clauses
    pub clauses: Vec<Vec<Lit>>,
    // The first derived clause id
    pub id_start: u32,
    // The last derived clause id
    pub id_end: u32,
}

#[derive(Debug, Clone)]
pub struct LRUPLine {
    pub id: u32,
    pub clause_lits: Vec<Lit>,
    pub hints: Vec<u32>,
}

#[derive(Debug, Clone)]
pub struct Proof {
    pub header: ProofHeader,
    pub inputs: Vec<InputClause>,
    pub lrup_lines: Vec<LRUPLine>,
}
