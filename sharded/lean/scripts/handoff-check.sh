#!/usr/bin/env bash
# Mechanical checks on the formal development, as a script.
#
# Exits non-zero if any check fails, so it can gate CI.
#
#   ./scripts/handoff-check.sh [declaration]
#
# The declaration defaults to `Soundness.V4.Model.main_theorem_sharded`.
# What this cannot check is whether that theorem says what the paper says —
# see the note it prints at the end.

set -uo pipefail
cd "$(dirname "$0")/.."

CAPSTONE="${1:-Soundness.V4.Model.main_theorem_sharded}"
LIB="Soundness"
failed=0

ok()   { printf '  \033[32mok\033[0m   %s\n' "$1"; }
bad()  { printf '  \033[31mFAIL\033[0m %s\n' "$1"; failed=1; }
note() { printf '  --   %s\n' "$1"; }

echo "[handoff] $LIB — checking $CAPSTONE"
echo

# 1. It builds. Nothing below means anything if this fails.
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT
if lake build > "$BUILD_LOG" 2>&1; then
  ok "lake build succeeds"
else
  bad "lake build fails — everything below is unreliable until it does"
  tail -n 20 "$BUILD_LOG" | sed 's/^/       /'
fi

# 2. No declaration reaches a sorry. Lean warns per declaration, including for
#    ones nothing references, so this is the transitive answer and the grep
#    below is not.
# Both spellings, and in single quotes. Lean writes the warning with backticks
# as of 4.33 and with straight quotes before it, and this gate is the one that
# says the development has no holes: matching only the old spelling passes a
# build that is nothing but holes.
#
# The dot is doing real work. Written as a character class inside double quotes,
# the backtick in it opens a command substitution: bash reports an unexpected
# EOF, the grep never runs, and the script prints "ok, no warnings" on a build
# full of sorries.
if grep -qE 'declaration uses .sorry.' "$BUILD_LOG"; then
  bad "the build reports declarations using sorry:"
  grep -E 'declaration uses .sorry.' "$BUILD_LOG" | sed 's/^/       /' | head -n 20
else
  ok "no 'declaration uses sorry' warnings in the build"
fi

# 3. The axiom profile of the headline. Asked of Lean rather than read off the
#    source, so a sorry reached through a dependency cannot hide.
AXIOMS="$(echo "import $LIB
#print axioms $CAPSTONE" | lake env lean --stdin 2>&1)"
LIST="$(printf '%s' "$AXIOMS" | sed -n 's/.*depends on axioms: *\[\(.*\)\].*/\1/p')"
if printf '%s' "$AXIOMS" | grep -q "does not depend on any axioms"; then
  ok "$CAPSTONE depends on no axioms at all"
elif [ -n "$LIST" ]; then
  # Compared entry by entry rather than by pattern: the three ambient axioms are
  # an exact set, and "contains propext" is not the question being asked.
  EXTRA=""
  OLDIFS="$IFS"; IFS=','
  for a in $LIST; do
    a="$(printf '%s' "$a" | tr -d '[:space:]')"
    case "$a" in
      propext|Classical.choice|Quot.sound|"") ;;
      *) EXTRA="$EXTRA $a" ;;
    esac
  done
  IFS="$OLDIFS"
  if [ -z "$EXTRA" ]; then
    ok "$CAPSTONE rests on the three ambient axioms and nothing else"
  elif printf '%s' "$EXTRA" | grep -q "sorryAx"; then
    bad "$CAPSTONE depends on sorryAx — it is not proved:$EXTRA"
  else
    bad "$CAPSTONE rests on axioms beyond the ambient three:$EXTRA"
  fi
elif printf '%s' "$AXIOMS" | grep -q "does not exist"; then
  # The build said yes and this said no, which is not a contradiction: lake
  # replays from an artifact cache, and a tree where a `.trace` and a `.hash`
  # sit beside no `.olean` is "up to date" to lake and unreadable to lean.
  # Writing an object file by hand — `lean Foo.lean -o .lake/build/…` — is what
  # produces that state, and it is the usual cause here.
  bad "$CAPSTONE cannot be read: an object file the import needs is not on disk,"
  printf '%s\n' "       even though the build above passed. Nothing is corrupt and nothing"
  printf '%s\n' "       needs deleting — the tree is inconsistent, not broken. Run"
  printf '%s\n' "       \`lake build $LIB\` again; if that does not settle it, something wrote"
  printf '%s\n' "       into .lake/build by hand."
  printf '%s\n' "$AXIOMS" | sed 's/^/       /' | head -n 3
else
  bad "could not read an axiom profile for $CAPSTONE"
  printf '%s\n' "$AXIOMS" | sed 's/^/       /' | head -n 5
fi

# 4. A sweep of the sources, which catches what a build cannot: an escape hatch
#    in a file nothing imports yet, and `native_decide`, which is trusted code
#    rather than a proof.
HITS="$(grep -rnE "\\bsorry\\b|\\badmit\\b|\\bnative_decide\\b|^[[:space:]]*axiom[[:space:]]" \
  --include='*.lean' "$LIB" 2>/dev/null | grep -v '^\s*--' || true)"
if [ -z "$HITS" ]; then
  ok "no sorry, admit, native_decide or axiom in $LIB/"
else
  bad "escape hatches in the sources:"
  echo "$HITS" | sed 's/^/       /' | head -n 20
fi

# 5. The audit-surface boundary is enforced on every build, not just documented.
# Anchored to the start of a line, so this finds *invocations*. Searching for
# the string anywhere matches `V4/Meta/ModelClosure.lean`, which defines the
# command — a project with no checks at all would have looked checked.
if grep -rqE '^#v4ModelClosure' --include='*.lean' "$LIB" 2>/dev/null; then
  if grep -q "OUTSIDE V4/Model/" "$BUILD_LOG"; then
    bad "a closure check failed — the surface leaks to constants outside Model/"
    grep -n "OUTSIDE V4/Model/" "$BUILD_LOG" | sed 's/^/       /' | head -n 10
  else
    ok "closure checks are present and passed"
  fi
else
  bad "no #v4ModelClosure in the sources — the audit surface is documented, not enforced"
fi

# 6. The surface states; it does not argue. A tactic block of any length inside
#    `Model/` means the working has moved in beside the claims, and the surface
#    stops being something a referee can read in one sitting. Counted rather than
#    forbidden: the headline's own proof is an assembly of a line or two.
SURFACE="$(awk '
  /^[[:space:]]*(private |protected )?(theorem|lemma)[[:space:]]/ {
    if (decl != "" && !sorried && proof > 3) print FILENAME ":" line ": " decl " (" proof " lines of proof)"
    decl = $0; line = FNR; proof = 0; sorried = 0; started = ($0 ~ /:=|[[:space:]]by[[:space:]]*$/)
    next
  }
  decl != "" {
    if ($0 ~ /\<(sorry|admit)\>/) { sorried = 1; next }
    if ($0 ~ /^[^[:space:]]/) {
      if (!sorried && proof > 3) print FILENAME ":" line ": " decl " (" proof " lines of proof)"
      decl = ""; next
    }
    if (!started) { started = ($0 ~ /:=|[[:space:]]by[[:space:]]*$/); next }
    if ($0 ~ /[^[:space:]]/ && $0 !~ /^[[:space:]]*--/) proof++
  }
  END { if (decl != "" && !sorried && proof > 3) print FILENAME ":" line ": " decl " (" proof " lines of proof)" }
' $(find "$LIB/Model" "$LIB/V4/Model" -name '*.lean' 2>/dev/null) 2>/dev/null || true)"
if [ -z "$SURFACE" ]; then
  ok "no proofs in $LIB/Model/ or $LIB/V4/Model/ — the surface states, Analysis/ proves"
else
  bad "proofs written into the audit surface:"
  echo "$SURFACE" | sed 's/^/       /' | head -n 10
fi

# 7. One name, one file. `V4/Model/Theorem.lean` is proved in
#    `V4/Analysis/TheoremProof.lean` rather than `V4/Analysis/Theorem.lean`, because a
#    basename is what every tab, log line and instruction actually says, and the
#    pair it would be ambiguous between is the statement and its proof.
CLASH="$(
  { find "$LIB/Model" "$LIB/V4/Model" -name '*.lean' 2>/dev/null | sed 's|.*/||' | sort -u
    find "$LIB/Analysis" "$LIB/V4/Analysis" -name '*.lean' 2>/dev/null | sed 's|.*/||' | sort -u
  } | sort | uniq -d
)"
if [ -z "$CLASH" ]; then
  ok "no file name is used in both $LIB/Model/ and $LIB/Analysis/"
else
  bad "the same file name is used on both sides of the surface:"
  for f in $CLASH; do
    printf '%s\n' "       $f — in $LIB/Model/ and in $LIB/Analysis/"
  done
fi

echo
if [ "$failed" -eq 0 ]; then
  echo "[handoff] the mechanical checks pass."
else
  echo "[handoff] the mechanical checks FAILED."
fi
cat <<'EOF'

Still unanswered by this script, because no script can answer it: whether
`Model/` states what the paper states. A development can pass every check above
and formalize the wrong theorem. Read the audit surface (`Model/`) side by side
with the paper to check that.
EOF
exit "$failed"
