#!/usr/bin/env python3
import sys
import argparse


def main():
    parser = argparse.ArgumentParser(
        description="Combine a CNF file with its no_deletions proof file, reindexing clause IDs."
    )
    parser.add_argument("cnf", help="Path to the .cnf file")
    parser.add_argument("no_deletions", help="Path to the .no_deletions file")
    parser.add_argument("-o", "--output", help="Output file (default: stdout)")
    args = parser.parse_args()

    with open(args.cnf, "r") as f:
        cnf_lines = f.readlines()

    header_idx = 0
    for i, line in enumerate(cnf_lines):
        if line.strip().startswith("p "):
            header_idx = i
            break

    header = cnf_lines[header_idx].strip().split()
    num_vars = int(header[2])
    num_cnf_clauses = int(header[3])
    cnf_clauses = cnf_lines[header_idx + 1:]

    with open(args.no_deletions, "r") as f:
        proof_lines = f.readlines()

    old_ids = []
    for line in proof_lines:
        old_ids.append(int(line.split(None, 1)[0]))

    id_map = {}
    for i in range(1, num_cnf_clauses + 1):
        id_map[i] = i
    for i, old_id in enumerate(old_ids):
        id_map[old_id] = num_cnf_clauses + 1 + i

    total_clauses = num_cnf_clauses + len(proof_lines)

    out = open(args.output, "w") if args.output else sys.stdout
    try:

        counter = 1
        out.write(cnf_lines[header_idx])
        for clause in cnf_clauses:
            literals = " ".join(clause.split())
            out.write(f"{counter} {literals}\n")
            counter += 1

        for line in proof_lines:
            tokens = line.split()
            new_id = id_map[int(tokens[0])]

            first_zero = tokens.index("0")
            literals = tokens[1 : first_zero + 1]

            hint_tokens = tokens[first_zero + 1 :]
            hints = []
            for t in hint_tokens:
                if t == "0":
                    hints.append("0")
                    break
                hints.append(str(id_map[int(t)]))

            out.write(f"{new_id} {' '.join(literals)} {' '.join(hints)}\n")
    finally:
        if args.output:
            out.close()


if __name__ == "__main__":
    main()
