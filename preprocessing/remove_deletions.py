#!/usr/bin/env python3

import sys


def resolve(remap, idx):
    while idx in remap:
        idx = remap[idx]
    return idx


def process_file(input_path, output_path):

    lines = []
    with open(input_path, "r") as fin:
        for line in fin:
            lines.append(line)

    remap = {}
    kept = 0
    removed_deletions = 0
    removed_rederivations = 0

    output_lines = []

    for line in lines:
        parts = line.split()
        if not parts:
            continue

        clause_id = parts[0]

        if len(parts) >= 2 and parts[1] == "d":
            removed_deletions += 1
            continue

        first_zero = parts.index("0", 1)
        hints = parts[first_zero + 1 : -1]

        if len(hints) == 1:
            original = resolve(remap, hints[0])
            remap[clause_id] = original
            removed_rederivations += 1
            continue

        remapped_hints = [resolve(remap, h) for h in hints]
        new_parts = parts[: first_zero + 1] + remapped_hints + ["0"]
        output_lines.append(" ".join(new_parts) + "\n")
        kept += 1

    with open(output_path, "w") as fout:
        for line in output_lines:
            fout.write(line)

    print(f"  {input_path}")
    print(f"    kept {kept:,} lines")
    print(f"    removed {removed_deletions:,} deletion lines")
    print(f"    removed {removed_rederivations:,} re-derivation lines (single hint)")
    print(f"    -> {output_path}")


def main():
    if len(sys.argv) != 3:
        print(f"Usage: {sys.argv[0]} <input_file> <output_file>", file=sys.stderr)
        sys.exit(1)

    process_file(sys.argv[1], sys.argv[2])


if __name__ == "__main__":
    main()
