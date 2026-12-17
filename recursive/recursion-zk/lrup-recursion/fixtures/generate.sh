#!/bin/sh
# Rebuild the hole7 fixture certificates from hole7.lrup, and
# verify each against hole7.cnf.
#
# Uses a plain release build of starkunsat, never a binary left in target/ by
# a test run (which can carry lrup-backend-p3's test hooks; see the top-level
# README). The PoW grinds are nondeterministic, so the bytes differ on every
# run; the shard layouts do not.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
(cd "$root/lrup" && cargo build --release --locked -p lrup-cli)
bin="$root/lrup/target/release/starkunsat"
cd "$here"

# verify <cert> <shards>: must verify; <shards> is "mono" or the shard count.
verify() {
    log=$("$bin" --verify hole7.cnf "$1")
    echo "$log"
    if [ "$2" = mono ]; then
        if echo "$log" | grep -q '^sharded certificate'; then
            echo "$1: expected a monolithic certificate" >&2
            exit 1
        fi
    elif ! echo "$log" | grep -qx "sharded certificate: $2 shard(s)"; then
        echo "$1: expected $2 shards" >&2
        exit 1
    fi
}

# Monolithic.
"$bin" --prove hole7.lrup -o hole7.mono.cert
verify hole7.mono.cert mono

# K = 2: budget-planned, each table padded to its next power of two.
"$bin" --prove --mem-budget 2G hole7.lrup -o hole7.k2.cert
verify hole7.k2.cert 2

# K = 5: cap-driven, every T_derived/T_hint/T_conflict padded to exactly
# 2^14/2^17/2^13 rows (shard 0 adds T_input).
"$bin" --prove --shard-caps 14,17,13 hole7.lrup -o hole7.k5.cert
verify hole7.k5.cert 5

ls -l hole7.*.cert
