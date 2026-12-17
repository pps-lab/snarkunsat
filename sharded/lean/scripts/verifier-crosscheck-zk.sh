#!/usr/bin/env bash
# Cross-check the Lean sharded ZK verifier with a private formula and private shard boundaries
# (`starkunsat-verify-v4 --zk <cert.fcom> <cert>`, i.e. `Verifier.V4.zkVerify (m := Id)
# Poseidon2W12.permute`; sharded ZK certificates `LRUPZKS4` only; the statement is the prover's
# formula commitment, no CNF; soundness: `Verifier/V4/Spec/ZkMain.lean`)
# against the Rust `zk-starkunsat` tool of zk-optimized-lrup (formats
# `LRUPFCM2` / `LRUPZKS4`: no `id_end` in the certificate, the shards' id bases come from the
# declared table heights).
#
#   ./scripts/verifier-crosscheck-zk.sh                 # TINY, 1 and 2 shards, the tamper set
#   ./scripts/verifier-crosscheck-zk.sh <proof.lrup>    # 2 shards: acceptance, wrong .fcom
#
# The Rust tree is read-only here: the tool is never rebuilt.  ZK_REPO (default this
# checkout) and, optionally, ZK_REV pin it: the script fails if ZK_REV is set and
# zk-optimized-lrup/'s non-Markdown files at ZK_REPO's HEAD are not those of ZK_REV, or if a Rust source is newer
# than the tool (ZK_ALLOW_STALE=1 overrides, for development only).  ZK_RUST: the tool, e.g.
# built with `cargo build --release --locked -p lrup-cli` in zk-optimized-lrup/ (the
# toolchain is pinned by rust-toolchain.toml at the repository root).  ZK_MS (TINY only): the
# `--shard-lines` values to run, default "5 3"; run "5" and "3" separately to keep each run
# short.  ZK_BUDGET (e.g. 6600M): also prove the instance with `--mem-budget $ZK_BUDGET`, the
# layout cut by row weight, and check it like the others.  XCHECK_TIMEOUT: seconds allowed per tool run (default 3600).  On a many-core machine
# set RAYON_NUM_THREADS (e.g. 12): the prover takes every core otherwise.  Steps:
#   1. Rust proves `--prove --zk --shard-lines M` (writing <cert>.fcom, <cert>.fopen): TINY at
#      M = 5 and 3 (1 and 2 shards), or the given proof at the largest M giving 2 shards; and,
#      for "another formula", TINY with the literals of clause 1 swapped (`--prove --zk`);
#      TINY only: TINY with variables 2 and 3 renamed to 2^20 + 1 and 2^31 - 1 (above the
#      2^20 cap of the former literal range check), which both must accept;
#   2. Rust (`--verify --zk <fcom> <cert>`) and Lean (`--zk <fcom> <cert>`) both accept every
#      sharded certificate, and both reject it against the other formula's .fcom, also with
#      the certificate's embedded com_F replaced by that one;
#   3. TINY only, per certificate: both reject single-bit flips at 3 offsets, a truncation,
#      and for the 2-shard one a shard swap and a dropped shard; and one extra hidden
#      random-codeword value in shard 0's hiding preprocessed round (commit-surgery.py zk
#      hidden-pre); a disagreement is a failure, a variant both accept is reported;
#   4. TINY only, cross-kind refusals, exit code 2: from both tools a non-ZK sharded
#      certificate (`LRUPSHD1`) under --zk, a `LRUPZKS4` certificate without --zk, a CNF as the
#      statement under --zk, an old `LRUPFCM1` commitment as the statement; from Lean an old
#      `LRUPZKS1`, `LRUPZKS2` or `LRUPZKS3` certificate under --zk (Rust refuses `LRUPZKS2` and
#      `LRUPZKS3` by name with exit code 1, a decoding error) and a non-ZK commitment
#      (`LRUPCOM1`) as the statement (the `LRUPSHD1`/`LRUPZKS1`/`LRUPZKS2`/`LRUPZKS3`/`LRUPFCM1`
#      files are a ZK certificate or `.fcom` with its magic rewritten: both tools refuse on
#      the magic, before decoding).
# Prints timings.  Exits non-zero on any failure.  Lean runs are capped at 10G, Rust runs at
# 12G (ZK proofs take 5-8 GB) when `systemd-run --user` works; `lake` runs through flock.

set -uo pipefail
cd "$(dirname "$0")/.."

ZK_REPO="${ZK_REPO:-$(cd .. && pwd)}"
ZK_REV="${ZK_REV:-}"   # optional: required commit of zk-optimized-lrup/ (non-Markdown files)
XT="${XCHECK_TIMEOUT:-3600}"
RUST="${ZK_RUST:-$ZK_REPO/zk-optimized-lrup/target/release/zk-starkunsat}"
LEAN=".lake/build/bin/starkunsat-verify-v4"
if systemd-run --user --scope -q --collect -p MemoryMax=1G -p MemorySwapMax=0 true >/dev/null 2>&1; then
  W10="systemd-run --user --scope -q --collect -p MemoryMax=10G -p MemorySwapMax=0 timeout $XT"
  W12="systemd-run --user --scope -q --collect -p MemoryMax=12G -p MemorySwapMax=0 timeout $XT"
else
  echo "(systemd-run --user unavailable: no memory caps, timeouts only)"
  W10="timeout $XT"; W12="timeout $XT"
fi
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
fail=0; malleable=0
now() { date +%s%N; }
ms() { echo $(( ($2 - $1) / 1000000 )); }

# --- the Rust tool (never rebuilt here) -------------------------------------------------------
CODE=(zk-optimized-lrup ':(exclude)*.md')
[ -z "$ZK_REV" ] || git -C "$ZK_REPO" diff --quiet "$ZK_REV" HEAD -- "${CODE[@]}" 2>/dev/null \
  || { echo "zk-optimized-lrup/ in $ZK_REPO (HEAD) differs from $ZK_REV outside Markdown"; exit 2; }
[ -z "$(git -C "$ZK_REPO" status --porcelain -- "${CODE[@]}")" ] \
  || echo "(warning: uncommitted changes under zk-optimized-lrup/; the Rust tool may not match the committed sources)"
[ -x "$RUST" ] || { echo "no Rust tool at $RUST (build it in the Rust tree)"; exit 2; }
if [ -n "$(find "$ZK_REPO/zk-optimized-lrup/crates" "$ZK_REPO/zk-optimized-lrup/vendor" -name '*.rs' -newer "$RUST" | head -1)" ]; then
  if [ -n "${ZK_ALLOW_STALE:-}" ]; then echo "(warning: the Rust tool is older than its sources; ZK_ALLOW_STALE set, continuing)"
  else echo "the Rust tool $RUST is older than its sources (rebuild it in the Rust tree)"; exit 2; fi
fi
echo "Rust: $RUST (last code commit $(git -C "$ZK_REPO" log -1 --format=%h -- "${CODE[@]}"), HEAD $(git -C "$ZK_REPO" log -1 --format=%h))"
$W10 flock .lake.lock lake build starkunsat-verify-v4 >/dev/null 2>&1 || { echo "lake build starkunsat-verify-v4 failed"; exit 2; }

# --- the instance ----------------------------------------------------------------------------
tiny() { printf '%s\n' 'p cnf 4 8' "1 $1 0" '2 -1 -2 3 0' '3 2 3 -4 0' '4 -2 -3 4 0' '5 -1 -3 -4 0' \
  '6 1 3 4 0' '7 -1 2 4 0' '8 1 -2 -4 0' '9 1 2 0 1 6 3 0' '10 1 3 0 9 8 6 0' '11 1 0 10 9 4 8 0' \
  '12 2 0 11 7 5 3 0' '13 0 11 12 2 4 5 0'; }
tiny '1 2 -3' > "$TMP/tiny.lrup"; tiny '2 1 -3' > "$TMP/other.lrup"
# TINY over variables 1, 2^20 + 1, 2^31 - 1, 4: beyond the 2^20 cap of the former range check
python3 -I -c 'import sys
ren = {"2": "1048577", "3": "2147483647"}
out = []
for k, l in enumerate(open(sys.argv[1]).read().split("\n")):
    t = l.split()
    if k == 0 and t: t[2] = "2147483647"
    elif t:
        z = t.index("0", 1)   # clause id, literals, 0, hints (clause ids), 0
        t[1:z] = [("-" if x[0] == "-" else "") + ren.get(x.lstrip("-"), x.lstrip("-")) for x in t[1:z]]
    out.append(" ".join(t))
open(sys.argv[2], "w").write("\n".join(out))' "$TMP/tiny.lrup" "$TMP/bigvar.lrup"
printf '%s\n' 'p cnf 4 8' '1 2 -3 0' '-1 -2 3 0' '2 3 -4 0' '-2 -3 4 0' '-1 -3 -4 0' '1 3 4 0' \
  '-1 2 4 0' '1 -2 -4 0' > "$TMP/tiny.cnf"
if [ $# -ge 1 ]; then LRUP="$1"; FULL=0; else LRUP="$TMP/tiny.lrup"; FULL=1; fi
L=$(python3 -I -c 'import sys
ls = open(sys.argv[1]).read().split("\n"); m = int(ls[0].split()[3])
print(len([l for l in ls[m + 1:] if l.strip()]))' "$LRUP")
echo "instance: $LRUP ($L derived lines)$([ $FULL = 1 ] && echo ', full tamper set')"

# --- proving ---------------------------------------------------------------------------------
nshards() { $RUST --plan --zk "$LRUP" --shard-lines "$1" 2>/dev/null | sed -n 's/^ZK layout: \([0-9]*\) shard(s).*/\1/p'; }
prove() { # out args...
  local out=$1; shift
  local t0; t0=$(now)
  $W12 "$RUST" --prove --zk "$@" -o "$TMP/$out.cert" >"$TMP/$out.log" 2>&1 || { echo "  Rust prover failed: $*"; tail -3 "$TMP/$out.log"; exit 2; }
  echo "  proved $out.cert ($*) in $(ms "$t0" "$(now)") ms, $(stat -c %s "$TMP/$out.cert") bytes, $(sed -n 's/.*T_input 2^\([0-9]*\) rows.*/T_input 2^\1/p' "$TMP/$out.log")"
}
echo "proving (Rust):"
prove other "$TMP/other.lrup"
if [ $FULL = 1 ]; then MS="${ZK_MS:-5 3}"
else m=$(( (L + 1) / 2 )); while [ "$m" -gt 1 ] && [ "$(nshards "$m")" -lt 2 ]; do m=$((m - 1)); done; MS="$m"; fi
CERTS=""
for m in $MS; do prove "m$m" --shard-lines "$m" "$LRUP"; CERTS="$CERTS m$m"; done
# ZK_BUDGET: also the weight-cut layout of `--mem-budget` (shards filled to the caps).
if [ -n "${ZK_BUDGET:-}" ]; then prove "w" --mem-budget "$ZK_BUDGET" "$LRUP"; CERTS="$CERTS w"; fi
[ $FULL = 1 ] && prove bigvar --shard-lines 5 "$TMP/bigvar.lrup"

# --- verdicts --------------------------------------------------------------------------------
lean_ok() { $W10 "$LEAN" --zk "$1" "$2" >/dev/null 2>&1; }
rust_ok() { $W12 "$RUST" --verify --zk "$1" "$2" >/dev/null 2>&1; }
expect_reject() { # label fcom cert
  local l=0 r=0
  lean_ok "$2" "$3" && l=1
  rust_ok "$2" "$3" && r=1
  if [ $l = 1 ] && [ $r = 1 ]; then echo "    note: both accept $1 (malleable)"; malleable=$((malleable + 1))
  elif [ $l = 1 ]; then echo "  FAIL Lean accepts $1 (Rust rejects)"; fail=1
  elif [ $r = 1 ]; then echo "  FAIL Rust accepts $1 but Lean rejects"; fail=1
  else return 0; fi
  return 1
}
nshards_of() { python3 -I -c 'import struct,sys; print(struct.unpack_from("<Q", open(sys.argv[1],"rb").read(), 60)[0])' "$1"; }

for c in $CERTS; do
  cert="$TMP/$c.cert"; fcom="$cert.fcom"; nsh=$(nshards_of "$cert")
  echo "certificate $c ($nsh shard(s), $(stat -c %s "$cert") bytes):"
  t0=$(now); rmsg=$($W12 "$RUST" --verify --zk "$fcom" "$cert" 2>&1); rs=$?; t1=$(now)
  [ $rs -eq 0 ] && echo "  ok   Rust verifier accepts ($(ms "$t0" "$t1") ms incl. startup; $(echo "$rmsg" | grep VERIFIED))" \
    || { echo "  FAIL Rust verifier rejects: $(echo "$rmsg" | tail -1)"; fail=1; }
  t0=$(now); out=$($W10 "$LEAN" --zk "$fcom" "$cert"); ls_=$?; t1=$(now)
  [ $ls_ -eq 0 ] && echo "  ok   Lean verifier accepts: $out ($(ms "$t0" "$t1") ms wall)" \
    || { echo "  FAIL Lean verifier rejects a genuine certificate: $out"; fail=1; }

  rejected=0; total=0
  total=$((total + 1)); expect_reject "another formula's .fcom" "$TMP/other.cert.fcom" "$cert" && rejected=$((rejected + 1))
  python3 -I -c "import sys;b=open(sys.argv[1],'rb').read();f=open(sys.argv[2],'rb').read();open(sys.argv[3],'wb').write(b[:8]+f[8:60]+b[60:])" \
    "$cert" "$TMP/other.cert.fcom" "$TMP/t.cert"
  total=$((total + 1)); expect_reject "another formula's .fcom, also embedded" "$TMP/other.cert.fcom" "$TMP/t.cert" && rejected=$((rejected + 1))
  if [ $FULL = 1 ]; then
    size=$(stat -c %s "$cert")
    for k in 1 2 3; do
      off=$(( (size * k) / 4 ))
      python3 -I -c "import sys;b=bytearray(open(sys.argv[1],'rb').read());b[int(sys.argv[2])]^=1;open(sys.argv[3],'wb').write(b)" \
        "$cert" "$off" "$TMP/t.cert"
      total=$((total + 1)); expect_reject "a bit-flip at byte $off" "$fcom" "$TMP/t.cert" && rejected=$((rejected + 1))
    done
    head -c $((size - 1)) "$cert" > "$TMP/t.cert"
    total=$((total + 1)); expect_reject "a truncation" "$fcom" "$TMP/t.cert" && rejected=$((rejected + 1))
    if [ "$nsh" -gt 1 ]; then
      for op in swap01 droplast; do
        python3 -I - "$cert" "$op" "$TMP/t.cert" <<'PY' || { echo "  FAIL shard surgery $op"; fail=1; continue; }
import sys, struct
sys.dont_write_bytecode = True
import importlib.util
spec = importlib.util.spec_from_file_location('cs', 'scripts/commit-surgery.py'); cs = importlib.util.module_from_spec(spec); spec.loader.exec_module(cs)
b = open(sys.argv[1], 'rb').read()
h = cs.ZK_HEADER; p = h + 8; parts = []
for _ in range(struct.unpack_from('<Q', b, h)[0]):
    end, _m = cs.zk_batch_proof(b, p); parts.append(b[p:end]); p = end
assert p == len(b)
if sys.argv[2] == 'swap01': parts[0], parts[1] = parts[1], parts[0]
else: parts = parts[:-1]
open(sys.argv[3], 'wb').write(b[:h] + struct.pack('<Q', len(parts)) + b''.join(parts))
PY
        total=$((total + 1)); expect_reject "shard surgery $op" "$fcom" "$TMP/t.cert" && rejected=$((rejected + 1))
      done
      python3 -I scripts/commit-surgery.py zk "$cert" hidden-pre "$TMP/t.cert" 0 || { echo "  FAIL surgery hidden-pre"; fail=1; }
      rmsg=$($W12 "$RUST" --verify --zk "$fcom" "$TMP/t.cert" 2>&1) && rv=accepts || rv="rejects: $(echo "$rmsg" | tail -1)"
      if lean_ok "$fcom" "$TMP/t.cert"; then echo "  FAIL Lean accepts an extra hidden value in shard 0's preprocessed round (Rust $rv)"; fail=1
      elif [ "$rv" = accepts ]; then echo "  FAIL Rust accepts an extra hidden value in shard 0's preprocessed round (Lean rejects)"; fail=1
      else echo "  ok   both reject an extra hidden value in shard 0's preprocessed round (Rust $rv)"; fi
    fi
  fi
  echo "  ok   Lean and Rust reject $rejected of $total tampered variants"
done

# --- variables above 2^20 (no variable cap since the I8' nonzero check) ------------------------
if [ $FULL = 1 ]; then
  cert="$TMP/bigvar.cert"; fcom="$cert.fcom"
  echo "certificate bigvar (TINY over variables 1, 2^20 + 1, 2^31 - 1, 4; $(nshards_of "$cert") shard(s)):"
  rmsg=$($W12 "$RUST" --verify --zk "$fcom" "$cert" 2>&1) \
    && echo "  ok   Rust verifier accepts ($(echo "$rmsg" | grep VERIFIED))" \
    || { echo "  FAIL Rust verifier rejects: $(echo "$rmsg" | tail -1)"; fail=1; }
  out=$($W10 "$LEAN" --zk "$fcom" "$cert") \
    && echo "  ok   Lean verifier accepts: $out" \
    || { echo "  FAIL Lean verifier rejects a genuine certificate: $out"; fail=1; }
  expect_reject "TINY's .fcom (the same formula up to renaming)" "$TMP/$(echo $CERTS | cut -d' ' -f1).cert.fcom" "$cert" \
    && echo "  ok   Lean and Rust reject it against TINY's .fcom"
fi

# --- cross-kind refusals -------------------------------------------------------------------------
if [ $FULL = 1 ]; then
  echo "cross-kind refusals:"
  first=$(echo $CERTS | cut -d' ' -f1); zcert="$TMP/$first.cert"; fcom="$zcert.fcom"
  magic() { python3 -I -c "import sys;b=open(sys.argv[1],'rb').read();open(sys.argv[3],'wb').write(sys.argv[2].encode()+b[8:])" "$zcert" "$1" "$2"; }
  magic LRUPSHD1 "$TMP/shd1.cert"; magic LRUPZKS1 "$TMP/zks1.cert"; magic LRUPZKS2 "$TMP/zks2.cert"; magic LRUPZKS3 "$TMP/zks3.cert"
  python3 -I -c "import sys;b=open(sys.argv[1],'rb').read();open(sys.argv[2],'wb').write(b'LRUPFCM1'+b[8:])" "$fcom" "$TMP/fcm1.fcom"
  python3 -I -c "import sys;open(sys.argv[1],'wb').write(b'LRUPCOM1'+bytes(112))" "$TMP/nonzk.commit"
  refuse() { # label expected-exit cmd...
    local label=$1 want=$2; shift 2
    local msg; msg=$("$@" 2>&1); local rc=$?
    if [ $rc -eq "$want" ]; then echo "  ok   $label: exit $rc ($(echo "$msg" | tail -1 | cut -c1-150))"
    else echo "  FAIL $label: exit $rc, expected $want ($(echo "$msg" | tail -1))"; fail=1; fi
  }
  refuse "Lean, a non-ZK sharded certificate (LRUPSHD1) under --zk" 2 $W10 "$LEAN" --zk "$fcom" "$TMP/shd1.cert"
  refuse "Rust, a non-ZK sharded certificate (LRUPSHD1) under --zk" 2 $W12 "$RUST" --verify --zk "$fcom" "$TMP/shd1.cert"
  refuse "Lean, an old public-formula ZK certificate (LRUPZKS1) under --zk" 2 $W10 "$LEAN" --zk "$fcom" "$TMP/zks1.cert"
  refuse "Lean, an old range-check ZK certificate (LRUPZKS2) under --zk" 2 $W10 "$LEAN" --zk "$fcom" "$TMP/zks2.cert"
  refuse "Rust, an old range-check ZK certificate (LRUPZKS2) under --zk" 1 $W12 "$RUST" --verify --zk "$fcom" "$TMP/zks2.cert"
  refuse "Lean, an old public-boundary ZK certificate (LRUPZKS3) under --zk" 2 $W10 "$LEAN" --zk "$fcom" "$TMP/zks3.cert"
  refuse "Rust, an old public-boundary ZK certificate (LRUPZKS3) under --zk" 1 $W12 "$RUST" --verify --zk "$fcom" "$TMP/zks3.cert"
  refuse "Lean, an old formula commitment (LRUPFCM1) as the statement under --zk" 2 $W10 "$LEAN" --zk "$TMP/fcm1.fcom" "$zcert"
  refuse "Rust, an old formula commitment (LRUPFCM1) as the statement under --zk" 2 $W12 "$RUST" --verify --zk "$TMP/fcm1.fcom" "$zcert"
  refuse "Lean, a LRUPZKS4 certificate without --zk" 2 $W10 "$LEAN" "$TMP/nonzk.commit" "$zcert"
  refuse "Rust, a LRUPZKS4 certificate without --zk" 2 $W12 "$RUST" --verify "$TMP/tiny.cnf" "$zcert"
  refuse "Lean, a CNF as the statement under --zk" 2 $W10 "$LEAN" --zk "$TMP/tiny.cnf" "$zcert"
  refuse "Rust, a CNF as the statement under --zk" 2 $W12 "$RUST" --verify --zk "$TMP/tiny.cnf" "$zcert"
  refuse "Lean, a non-ZK commitment (LRUPCOM1) as the statement under --zk" 2 $W10 "$LEAN" --zk "$TMP/nonzk.commit" "$zcert"
fi

[ $malleable -gt 0 ] && echo "($malleable tampered variant(s) accepted by both verifiers: malleable bytes)"
[ $fail -eq 0 ] && echo "crosscheck passed" || echo "crosscheck FAILED"
exit $fail
