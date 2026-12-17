use std::env;
use std::fs;
use std::io::{self, Read};
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();

    let input = match args.get(1) {
        Some(path) => fs::read_to_string(path).unwrap_or_else(|e| {
            eprintln!("error reading {path}: {e}");
            process::exit(1);
        }),
        None => {
            let mut buf = String::new();
            io::stdin().read_to_string(&mut buf).unwrap_or_else(|e| {
                eprintln!("error reading stdin: {e}");
                process::exit(1);
            });
            buf
        }
    };

    let proof = lrup_core::parse_lrup(&input);
    let trace = lrup_trace::generate(&proof);

    // T_input
    println!("=== T_input ({} rows) ===", trace.input_rows.len());
    println!(
        "{:>4}  {:>4}  {:>5}  {:>8}  {:>4}",
        "id", "pos", "lit", "is_last", "use"
    );
    for r in &trace.input_rows {
        println!(
            "{:>4}  {:>4}  {:>5}  {:>8}  {:>4}",
            r.id,
            r.pos,
            r.lit,
            r.is_last as u8,
            r.use_count
        );
    }

    // T_derived
    println!();
    println!("=== T_derived ({} rows) ===", trace.derived_rows.len());
    println!(
        "{:>4}  {:>4}  {:>5}  {:>8}  {:>4}  {:>5}",
        "id", "pos", "lit", "is_last", "use", "mult"
    );
    for r in &trace.derived_rows {
        println!(
            "{:>4}  {:>4}  {:>5}  {:>8}  {:>4}  {:>5}",
            r.id,
            r.pos,
            r.lit,
            r.is_last as u8,
            r.use_count,
            r.mult
        );
    }

    // T_hint
    println!();
    println!("=== T_hint ({} rows) ===", trace.hint_rows.len());
    println!(
        "{:>5}  {:>4}  {:>5}  {:>4}  {:>5}  {:>8}  {:>4}  {:>5}  {:>5}  {:>5}",
        "line", "h", "hidx", "pos", "lit", "is_unit", "s_u", "seen", "last", "mult"
    );
    for r in &trace.hint_rows {
        println!(
            "{:>5}  {:>4}  {:>5}  {:>4}  {:>5}  {:>8}  {:>4}  {:>5}  {:>5}  {:>5}",
            r.line,
            r.h,
            r.hidx,
            r.pos,
            r.lit,
            r.is_unit as u8,
            r.s_u,
            r.seen,
            r.last as u8,
            r.mult
        );
    }

    // T_conflict
    println!();
    println!("=== T_conflict ({} rows) ===", trace.conflict_rows.len());
    println!(
        "{:>5}  {:>4}  {:>4}  {:>5}  {:>4}  {:>5}  {:>4}",
        "line", "h", "pos", "lit", "s_u", "last", "hi"
    );
    for r in &trace.conflict_rows {
        println!(
            "{:>5}  {:>4}  {:>4}  {:>5}  {:>4}  {:>5}  {:>4}",
            r.line, r.h, r.pos, r.lit, r.s_u, r.last as u8, r.hi
        );
    }

    // T_range (only non-zero entries)
    let nonzero: Vec<_> = trace
        .range_mults
        .iter()
        .enumerate()
        .filter(|&(_, m)| *m > 0)
        .collect();
    println!();
    println!(
        "=== T_range ({} non-zero of {} entries) ===",
        nonzero.len(),
        trace.range_mults.len()
    );
    println!("{:>6}  {:>5}", "val", "mult");
    for (val, mult) in &nonzero {
        println!("{:>6}  {:>5}", val, mult);
    }

}
