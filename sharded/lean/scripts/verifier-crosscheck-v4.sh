#!/usr/bin/env bash
# Cross-check the Lean v4 verifier (`starkunsat-verify-v4`: a one-time `--setup` of each
# formula, i.e. `Verifier.V4.setup (m := Id) Poseidon2W12.permute`, then
# `Verifier.V4.verifyWithCommitment (m := Id) Poseidon2W12.permute` against the formula
# commitment file; sharded certificates only) against the Rust `starkunsat` tool (spec v4.1:
# cubic trinomial challenge field x^3 - x - 1, 2^20-row range table, LogUp size cap 2^55) of
# this repository (set STARKUNSAT_REPO to use another checkout; set STARKUNSAT_REV to require
# that the Rust sources were last changed at that commit; the working tree is used as it is,
# so uncommitted Rust changes are included).
#
#   ./scripts/verifier-crosscheck-v4.sh [<proof.lrup> <formula.cnf>]
#
# Without arguments it generates a small random 3-SAT refutation (cadical + lrat-trim + the
# repo's preprocessing/*.py; set CADICAL and LRAT_TRIM to the tools).  Then:
#   0. runs the Lean `--setup` on the formula and on the "different formula" of step 3 (Rust
#      verifies against the formula itself; the Lean verifier against its formula commitment);
#   1. proves it as exactly 1, 2 and 3 shards (the CLI's --mem-budget, searched with --plan
#      until the planner yields that many shards; where no budget does, e.g. for TINY, whose
#      2^20-row T_range fixes the minimum shard size, explicit --shard-ends at evenly spaced
#      derived lines), and monolithically (no --mem-budget);
#   2. checks that the Rust verifier and the Lean verifier both accept each sharded
#      certificate, and that the Lean verifier rejects the monolithic one (Rust accepts it);
#   3. checks that the Lean verifier rejects, for each certificate, single-bit flips at 12
#      offsets, a truncation, and the certificate against a different formula, and, for the
#      multi-shard ones, a shard-order swap and a dropped shard (last, and for 3 shards also
#      the middle one).  Each tampered certificate is also given to Rust: a disagreement is a
#      failure, and a flip both accept (a byte no check reads, e.g. a commit-phase PoW
#      witness at 0 PoW bits) is reported as malleable, not as a failure;
#   4. commitment-length malleability: for each certificate, the Lean verifier rejects it
#      with one extra digest appended to shard 0's main commitment, and (separately) to its
#      first FRI commit-phase commitment (for multi-shard certificates also the last shard's),
#      by `scripts/commit-surgery.py`, and the rejection is `commitsOK`'s
#      (`starkunsat-verify-v4 --commits`).  Rust's verdict is reported, not checked (Rust's
#      own cap-size check, `lrup-backend-p3/src/caps.rs`, rejects these as `CapMismatch`).
# Prints timings.  Exits non-zero on any failure.
#
# Every Lean run is capped at 7G and every Rust run at 12G when
# `systemd-run --user` works; otherwise (e.g. on an HPC node without a user systemd
# instance) only the `timeout`s apply.  `lake` runs through `flock .lake.lock`.

set -uo pipefail
cd "$(dirname "$0")/.."

REPO="${STARKUNSAT_REPO:-$(cd .. && pwd)}"
PREP="${STARKUNSAT_PREPROCESSING:-$REPO/../preprocessing}"   # remove_deletions.py, combine_cnf.py
REV="${STARKUNSAT_REV:-}"   # optional: required last commit touching lrup/crates, lrup/vendor, lrup/Cargo.*
CARGO="${CARGO:-cargo}"
RUST="$REPO/lrup/target/release/starkunsat"
LEAN=".lake/build/bin/starkunsat-verify-v4"
if systemd-run --user --scope -q --collect -p MemoryMax=1G -p MemorySwapMax=0 true >/dev/null 2>&1; then
  W7="systemd-run --user --scope -q --collect -p MemoryMax=7G -p MemorySwapMax=0 timeout 1800"
  W12="systemd-run --user --scope -q --collect -p MemoryMax=12G -p MemorySwapMax=0 timeout 3600"
else
  echo "(systemd-run --user unavailable: no memory caps, timeouts only)"
  W7="timeout 1800"
  W12="timeout 3600"
fi
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
fail=0; malleable=0

now() { date +%s%N; }
ms() { echo $(( ($2 - $1) / 1000000 )); }

# --- the Rust tool at $REV -------------------------------------------------------------------
# Compare the Rust sources' last commit (not HEAD: docs-only commits must not fail the pin).
head_rev="$(git -C "$REPO" log -1 --format=%h --abbrev=7 -- lrup/crates lrup/vendor lrup/Cargo.toml lrup/Cargo.lock 2>/dev/null)"
[ -z "$REV" ] || [ "$head_rev" = "$REV" ] || { echo "Rust sources in $REPO last changed at $head_rev, expected $REV"; exit 2; }
[ -z "$(git -C "$REPO" status --porcelain -- lrup/crates lrup/vendor lrup/Cargo.toml lrup/Cargo.lock)" ] \
  || echo "(warning: uncommitted changes under lrup/; the Rust tool is not exactly ${REV:-$head_rev})"
if [ ! -x "$RUST" ] || [ -n "$(find "$REPO/lrup/crates" "$REPO/lrup/vendor" -name '*.rs' -newer "$RUST" | head -1)" ]; then
  echo "building the Rust tool"
  (cd "$REPO/lrup" && $W12 $CARGO build --release --locked -p lrup-cli) >/dev/null 2>&1 \
    || { echo "cargo build failed"; exit 2; }
fi
$W7 flock .lake.lock lake build starkunsat-verify-v4 >/dev/null 2>&1 || { echo "lake build starkunsat-verify-v4 failed"; exit 2; }

# --- the instance --------------------------------------------------------------------------
if [ $# -ge 2 ]; then LRUP="$1"; CNF="$2"
else
  CADICAL="${CADICAL:-cadical}"; LRAT_TRIM="${LRAT_TRIM:-lrat-trim}"
  python3 -I -c 'import random
n,m=200,1000; random.seed(4)
print(f"p cnf {n} {m}")
for _ in range(m):
    vs=random.sample(range(1,n+1),3)
    print(" ".join(str(v if random.random()<.5 else -v) for v in vs)+" 0")' > "$TMP/g.cnf"
  "$CADICAL" -n --lrat=true --binary=false "$TMP/g.cnf" "$TMP/g.lrat" >/dev/null
  "$LRAT_TRIM" -a "$TMP/g.cnf" "$TMP/g.lrat" "$TMP/g.trimmed" >/dev/null
  python3 -I "$PREP/remove_deletions.py" "$TMP/g.trimmed" "$TMP/g.nodel" >/dev/null
  python3 -I "$PREP/combine_cnf.py" "$TMP/g.cnf" "$TMP/g.nodel" -o "$TMP/g.lrup"
  LRUP="$TMP/g.lrup"; CNF="$TMP/g.cnf"
fi
echo "instance: $LRUP ($(grep -c . "$LRUP") lines), $CNF"

# --- byte surgery on sharded certificates (bincode layout of Verifier/V4/Exec/Cert.lean:
# an extension element is 3 u64 = 24 bytes, a digest 6 u64 = 48 bytes) ---------------------
cat > "$TMP/shards.py" <<'EOF'
import sys, struct
def walk(b):
    """Byte ranges of the shards of an LRUPSHD1 certificate."""
    p = 8
    def u64():
        nonlocal p; v = struct.unpack_from('<Q', b, p)[0]; p += 8; return v
    def u8():
        nonlocal p; v = b[p]; p += 1; return v
    def fixed(sz):
        nonlocal p; n = u64(); p += n * sz
    def skip(n):
        nonlocal p; p += n
    def opt(f):
        if u8(): f()
    def vec(f):
        for _ in range(u64()): f()
    commit = lambda: fixed(48)
    efs = lambda: fixed(24)
    def opened():
        efs(); opt(efs); opt(efs); opt(efs); vec(efs); opt(efs)
    def inst():
        opened(); efs(); efs()
    def batch_opening():
        vec(lambda: fixed(8)); fixed(48)
    def step():
        u8(); efs(); fixed(48)
    def query():
        vec(batch_opening); vec(step)
    def fri():
        vec(commit); fixed(8); vec(query); efs(); skip(8)
    def batch_proof():
        commit(); opt(commit); commit(); opt(commit); vec(inst); fri()
        vec(lambda: opt(lambda: skip(24))); fixed(8)
    n = u64(); ranges = []
    for _ in range(n):
        s = p; batch_proof(); p += 4; ranges.append((s, p))
    assert p == len(b), (p, len(b))
    return ranges
src, op, dst = sys.argv[1], sys.argv[2], sys.argv[3]
b = open(src, 'rb').read()
r = walk(b)
parts = [b[s:e] for s, e in r]
if op == 'swap01': parts[0], parts[1] = parts[1], parts[0]
elif op == 'droplast': parts = parts[:-1]
elif op == 'dropmid': parts = parts[:1] + parts[2:]
elif op == 'count': print(len(parts)); sys.exit(0)
else: sys.exit('unknown op')
open(dst, 'wb').write(b[:8] + struct.pack('<Q', len(parts)) + b''.join(parts))
EOF

# a different formula: drop the last literal of the last clause line
python3 -I -c "import sys;l=open(sys.argv[1]).read().rstrip().split('\n');t=l[-1].split();l[-1]=' '.join(t[:-2]+t[-1:]) if len(t)>2 else l[-1];open(sys.argv[2],'w').write('\n'.join(l)+'\n')" \
  "$CNF" "$TMP/other.cnf"

# --- the Lean setup: one commitment per formula -------------------------------------------------
echo "setup (Lean):"
commitof() { if [ "$1" = "$CNF" ]; then echo "$TMP/main.commit"; else echo "$TMP/other.commit"; fi; }
for f in "$CNF" "$TMP/other.cnf"; do
  out=$($W7 "$LEAN" --setup "$f" "$(commitof "$f")") || { echo "  FAIL Lean setup of $f: $out"; exit 2; }
  echo "  $(basename "$f"): $out"
done

# --- proving ---------------------------------------------------------------------------------
prove() { # out [budget]
  local t0 t1; t0=$(now)
  if [ -n "${2:-}" ]; then $W12 "$RUST" --prove --mem-budget "$2" "$LRUP" -o "$1" >/dev/null || return 1
  else $W12 "$RUST" --prove "$LRUP" -o "$1" >/dev/null || return 1; fi
  t1=$(now); echo "  proved $(basename "$1") in $(ms $t0 $t1) ms, $(stat -c %s "$1") bytes"
}
budget_for() { # number of shards -> a --mem-budget giving exactly that many
  for b in 16G 8G 4G 3G 2560M 2G 1920M 1856M 1792M 1728M 1664M 1600M 1536M 1472M 1408M 1G 768M 512M; do
    n=$($RUST --plan "$LRUP" --mem-budget "$b" 2>/dev/null | sed -n 's/^\([0-9]*\) shard(s).*/\1/p')
    [ "$n" = "$1" ] && { echo "$b"; return 0; }
  done
  return 1
}

echo "proving (Rust ${REV:-$head_rev}):"
prove "$TMP/mono.cert" || { echo "Rust prover failed"; exit 2; }
CERTS=""
ends_for() { # number of shards -> --shard-ends at evenly spaced derived lines
  python3 -I -c 'import sys
k = int(sys.argv[2]); ls = open(sys.argv[1]).read().split("\n")
m = int(ls[0].split()[3]); ids = [int(l.split()[0]) for l in ls[m + 1:] if l.strip()]
n = len(ids)
if n < k + 1 or n - n * (k - 1) // k < 2: sys.exit(1)
print(",".join(str(ids[n * j // k - 1]) for j in range(1, k)) + ("," if k > 1 else "") + str(ids[-1]))' "$LRUP" "$1"
}
prove_ends() { # out ends
  local t0 t1; t0=$(now)
  $W12 "$RUST" --prove --shard-ends "$2" "$LRUP" -o "$1" >/dev/null || return 1
  t1=$(now); echo "  proved $(basename "$1") (--shard-ends $2) in $(ms $t0 $t1) ms, $(stat -c %s "$1") bytes"
}
for k in 1 2 3; do
  if b=$(budget_for $k); then
    prove "$TMP/s$k.cert" "$b" || { echo "Rust sharded prover failed"; exit 2; }
  elif e=$(ends_for $k); then
    prove_ends "$TMP/s$k.cert" "$e" || { echo "Rust sharded prover failed"; exit 2; }
  else
    echo "  cannot make $k shards for this instance"; fail=1; continue
  fi
  CERTS="$CERTS s$k"
done

# --- verdicts --------------------------------------------------------------------------------
lean_ok() { $W7 "$LEAN" "$(commitof "$1")" "$2" >/dev/null 2>&1; } # cnf cert: against the cnf's commitment
rust_ok() { $W12 "$RUST" --verify "$1" "$2" >/dev/null 2>&1; }

expect_reject() { # label cnf cert
  local l=0 r=0
  lean_ok "$2" "$3" && l=1
  rust_ok "$2" "$3" && r=1
  if [ $l = 1 ] && [ $r = 1 ]; then echo "    note: both accept $1 (malleable)"; malleable=$((malleable + 1))
  elif [ $l = 1 ]; then echo "  FAIL Lean accepts $1 (Rust rejects)"; fail=1
  elif [ $r = 1 ]; then echo "  FAIL Rust accepts $1 but Lean rejects"; fail=1
  else return 0; fi
  return 1
}

echo "certificate mono (monolithic, not accepted by the sharded-only Lean verifier):"
rust_ok "$CNF" "$TMP/mono.cert" && echo "  ok   Rust verifier accepts" \
  || { echo "  FAIL Rust verifier rejects"; fail=1; }
out=$($W7 "$LEAN" "$TMP/main.commit" "$TMP/mono.cert") && { echo "  FAIL Lean verifier accepts a monolithic certificate: $out"; fail=1; } \
  || echo "  ok   Lean verifier rejects it: $out"

for c in $CERTS; do
  cert="$TMP/$c.cert"
  echo "certificate $c:"
  t0=$(now); rust_ok "$CNF" "$cert"; rs=$?; t1=$(now)
  [ $rs -eq 0 ] && echo "  ok   Rust verifier accepts ($(ms $t0 $t1) ms incl. startup)" \
    || { echo "  FAIL Rust verifier rejects"; fail=1; }
  t0=$(now); out=$($W7 "$LEAN" "$TMP/main.commit" "$cert"); ls_=$?; t1=$(now)
  [ $ls_ -eq 0 ] && echo "  ok   Lean verifier accepts: $out ($(ms $t0 $t1) ms wall)" \
    || { echo "  FAIL Lean verifier rejects a genuine certificate: $out"; fail=1; }

  rejected=0; total=0
  size=$(stat -c %s "$cert")
  for k in 1 2 3 4 5 6 7 8 9 10 11 12; do
    off=$(( (size * k) / 13 ))
    python3 -I -c "import sys;b=bytearray(open(sys.argv[1],'rb').read());b[int(sys.argv[2])]^=1;open(sys.argv[3],'wb').write(b)" \
      "$cert" "$off" "$TMP/t.cert"
    total=$((total + 1)); expect_reject "a bit-flip at byte $off" "$CNF" "$TMP/t.cert" && rejected=$((rejected + 1))
  done
  head -c $((size - 1)) "$cert" > "$TMP/t.cert"
  total=$((total + 1)); expect_reject "a truncation" "$CNF" "$TMP/t.cert" && rejected=$((rejected + 1))
  total=$((total + 1)); expect_reject "another formula" "$TMP/other.cnf" "$cert" && rejected=$((rejected + 1))
  if [ "$c" != s1 ]; then
    for op in swap01 droplast $( [ "$c" = s3 ] && echo dropmid ); do
      python3 -I "$TMP/shards.py" "$cert" "$op" "$TMP/t.cert" || { echo "  FAIL shard surgery $op"; fail=1; continue; }
      total=$((total + 1)); expect_reject "shard surgery $op" "$CNF" "$TMP/t.cert" && rejected=$((rejected + 1))
    done
  fi
  echo "  ok   Lean and Rust reject $rejected of $total tampered variants"

  $W7 "$LEAN" --commits "$cert" >/dev/null 2>&1 \
    || { echo "  FAIL honest certificate fails commitsOK"; fail=1; }
  last=$(( $(python3 -I "$TMP/shards.py" "$cert" count -) - 1 ))
  for tgt in main:0 cp0:0 $( [ "$last" -gt 0 ] && echo "cp0:$last" ); do
    python3 -I scripts/commit-surgery.py v4 "$cert" "${tgt%%:*}" "$TMP/m.cert" "${tgt##*:}" \
      || { echo "  FAIL commit surgery $tgt"; fail=1; continue; }
    rmsg=$($W12 "$RUST" --verify "$CNF" "$TMP/m.cert" 2>&1) && rv=accepts || rv="rejects: $(echo "$rmsg" | tail -1)"
    cmsg=$($W7 "$LEAN" --commits "$TMP/m.cert" 2>&1 | grep 'commitsOK false' | head -1)
    if lean_ok "$CNF" "$TMP/m.cert"; then
      echo "  FAIL Lean accepts an extra digest in shard ${tgt##*:}'s ${tgt%%:*} commitment (Rust $rv)"; fail=1
    elif [ -z "$cmsg" ]; then
      echo "  FAIL extra digest in shard ${tgt##*:}'s ${tgt%%:*} commitment not caught by commitsOK"; fail=1
    else
      echo "  ok   Lean rejects an extra digest in shard ${tgt##*:}'s ${tgt%%:*} commitment ($cmsg); Rust $rv"
    fi
  done
done

[ $malleable -gt 0 ] && echo "($malleable tampered variant(s) accepted by both verifiers: malleable bytes)"
[ $fail -eq 0 ] && echo "crosscheck passed" || echo "crosscheck FAILED"
exit $fail
