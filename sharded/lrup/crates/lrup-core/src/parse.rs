use crate::types::{LRUPLine, InputClause, Lit, Proof, ProofHeader, VerifierInput};

/// Parse a plain DIMACS `.cnf` into the verifier's input — its entry point.
/// It reads the original formula and never sees the certificate.
///
/// `id_end` is the caller's claim about where the refutation ends; the CNF
/// cannot supply it.
pub fn parse_dimacs(input: &str, id_end: u32) -> VerifierInput {
    let mut lines = input.lines();

    let mut header_line = lines.next().expect("empty input");
    while header_line.starts_with('c') {
        header_line = lines.next().expect("empty input");
    }
    let header = parse_header(header_line);
    let n = header.num_input_clauses as usize;

    let mut clauses = Vec::with_capacity(n);
    for line in lines {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let lits: Vec<Lit> = line
            .split_whitespace()
            .map(|t| t.parse::<Lit>().expect("bad token"))
            .take_while(|&v| v != 0)
            .collect();
        assert!(!lits.is_empty(), "empty input clause");
        clauses.push(lits);
    }

    assert_eq!(clauses.len(), n, "expected {n} input clauses");
    VerifierInput {
        clauses,
        id_start: header.num_input_clauses as u32 + 1,
        id_end,
    }
}

pub fn parse_lrup(input: &str) -> Proof {
    let mut lines = input.lines();

    let mut header_line = lines.next().expect("empty input");

    // Skip comment lines starting with 'c'
    while header_line.starts_with('c') {
        header_line = lines.next().expect("empty input");
    }

    let header = parse_header(header_line);
    let n = header.num_input_clauses as usize;

    let mut inputs = Vec::with_capacity(n);
    let mut lrup_lines = Vec::new();

    for line in lines {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let tokens: Vec<i64> = line
            .split_whitespace()
            .map(|t| t.parse::<i64>().expect("bad token"))
            .collect();

        let id = tokens[0] as u32;
        let rest = &tokens[1..];
        let first_zero = rest
            .iter()
            .position(|&t| t == 0)
            .expect("no terminating zero");
        let lits: Vec<Lit> = rest[..first_zero].iter().map(|&v| v as Lit).collect();

        if inputs.len() < n {
            inputs.push(InputClause { id, lits });
        } else {
            let hint_slice = &rest[first_zero + 1..];
            let hint_end = hint_slice
                .iter()
                .position(|&t| t == 0)
                .expect("no hint terminator");
            let hints: Vec<u32> = hint_slice[..hint_end].iter().map(|&v| v as u32).collect();
            lrup_lines.push(LRUPLine {
                id,
                clause_lits: lits,
                hints,
            });
        }
    }

    assert_eq!(inputs.len(), n, "expected {n} input clauses");
    assert!(
        !lrup_lines.is_empty(),
        "proof must have at least one lrup line"
    );
    assert!(
        lrup_lines.last().unwrap().clause_lits.is_empty(),
        "last lrup line must derive empty clause"
    );

    Proof {
        header,
        inputs,
        lrup_lines,
    }
}

fn parse_header(line: &str) -> ProofHeader {
    let tokens: Vec<&str> = line.split_whitespace().collect();
    assert!(tokens[0] == "p" && tokens[1] == "cnf", "bad header");
    ProofHeader {
        num_vars: tokens[2].parse().expect("bad num_vars"),
        num_input_clauses: tokens[3].parse().expect("bad num_clauses"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

    #[test]
    fn parse_tiny() {
        let proof = parse_lrup(TINY);
        assert_eq!(proof.header.num_vars, 4);
        assert_eq!(proof.header.num_input_clauses, 8);
        assert_eq!(proof.inputs.len(), 8);
        assert_eq!(proof.lrup_lines.len(), 5);

        assert_eq!(proof.inputs[0].id, 1);
        assert_eq!(proof.inputs[0].lits, vec![1, 2, -3]);

        assert_eq!(proof.lrup_lines[0].id, 9);
        assert_eq!(proof.lrup_lines[0].clause_lits, vec![1, 2]);
        assert_eq!(proof.lrup_lines[0].hints, vec![1, 6, 3]);

        let last = proof.lrup_lines.last().unwrap();
        assert_eq!(last.id, 13);
        assert!(last.clause_lits.is_empty());
        assert_eq!(last.hints, vec![11, 12, 2, 4, 5]);
    }
}
