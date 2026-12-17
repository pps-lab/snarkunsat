#!/bin/sh
# check-pins.sh: fail if the pinned Plonky3 stack drifts (spec-v4 §7 "Pinned set"). Offline: reads only files and the git index.
#
#   1. Every p3-* package in lrup/Cargo.lock (and recursion-zk/lrup-recursion/Cargo.lock,
#      if it exists) is version $P3_VERSION, from crates.io or a local path (never git).
#   2. Every p3-* requirement in every Cargo.toml under lrup/ (vendor/ included) and
#      recursion-zk/lrup-recursion/ is exactly "=$P3_VERSION" (or `workspace = true`,
#      which inherits a checked requirement). A bare "$P3_VERSION" is a caret requirement
#      and would admit 0.9.x. [patch] entries may be path-only; a vendored p3-* package's
#      own [package] version must be $P3_VERSION.
#   3. The recursion-zk/Plonky3-recursion gitlink in the index is $PLONKY3_RECURSION_COMMIT.
#
# Paths are relative to ROOT, the directory holding lrup/ and recursion-zk/ (recursive/ in
# this repository).
#
# Usage: lrup/scripts/check-pins.sh [ROOT]      (default: two levels above this script)
# Exit status: 0 if every check passes, 1 otherwise.

set -eu

P3_VERSION="0.9.0-rc.2"

# Expected Plonky3-recursion commit (fork The-Ashwin-Karthikeyan/Plonky3-recursion). This
# must be bumped deliberately whenever the fork advances: push the fork
# commit first, then move the submodule, this constant and spec-v4 §7's pinned set in one
# superproject commit. A mismatch here is never fixed by editing this
# line alone.
PLONKY3_RECURSION_COMMIT="fba1d26c34b0a6559bb92036e903266383bf57ca"
SUBMODULE_PATH="recursion-zk/Plonky3-recursion"

# The Plonky3-recursion fork's own crates. They are named p3-* but are not Plonky3 releases:
# lrup-recursion takes them by path from the submodule (pinned by check 3), at the fork's
# workspace version. They are exempt from the p3 version pin only in that form.
FORK_CRATES="p3-circuit p3-circuit-prover p3-poseidon-circuit-cols p3-poseidon1-circuit-air p3-poseidon2-circuit-air p3-recursion p3-test-utils"
FORK_CRATE_VERSION="0.1.0"

if [ "$#" -ge 1 ]; then
    ROOT=$1
else
    ROOT=$(cd "$(dirname "$0")/../.." && pwd)
fi
cd "$ROOT"

status=0
fail() { printf 'FAIL: %s\n' "$*" >&2; status=1; }
ok() { printf 'ok:   %s\n' "$*"; }

# --- 1. lockfiles -----------------------------------------------------------------------

check_lockfile() {
    lock=$1
    # Prints "<line>\t<message>" per violation, then "COUNT\t<n>" (p3 packages seen).
    out=$(awk -v want="$P3_VERSION" -v fork="$FORK_CRATES" -v forkver="$FORK_CRATE_VERSION" '
        BEGIN { split(fork, f, " "); for (i in f) is_fork[f[i]] = 1 }
        function flush() {
            if (name ~ /^p3-/ && (name in is_fork)) {
                if (src != "" || ver != forkver)
                    printf "%d\t%s %s: the fork crate must be the submodule path package at %s (source %s)\n", line, name, ver, forkver, src
            } else if (name ~ /^p3-/) {
                n++
                if (ver != want)
                    printf "%d\t%s %s: version is not %s\n", line, name, ver, want
                if (src ~ /^git\+/)
                    printf "%d\t%s %s: git source %s (p3 must come from crates.io or the vendored path)\n", line, name, ver, src
            }
            name = ""; ver = ""; src = ""
        }
        /^\[\[package\]\]/ { flush(); line = FNR; next }
        /^\[/              { flush(); next }
        /^name = "/        { name = $3; gsub(/"/, "", name); next }
        /^version = "/     { ver = $3; gsub(/"/, "", ver); next }
        /^source = "/      { src = $3; gsub(/"/, "", src); next }
        END { flush(); printf "COUNT\t%d\n", n }
    ' "$lock")
    count=$(printf '%s\n' "$out" | sed -n 's/^COUNT	//p')
    errors=$(printf '%s\n' "$out" | grep -v '^COUNT	' || true)
    if [ -n "$errors" ]; then
        printf '%s\n' "$errors" | while IFS='	' read -r line msg; do
            printf 'FAIL: %s:%s: %s\n' "$lock" "$line" "$msg" >&2
        done
        status=1
    elif [ "$count" -eq 0 ]; then
        fail "$lock: no p3-* packages found (wrong file, or the lockfile is not resolved)"
    else
        ok "$lock: all $count p3-* packages are $P3_VERSION"
    fi
}

if [ -f lrup/Cargo.lock ]; then
    check_lockfile lrup/Cargo.lock
else
    fail "lrup/Cargo.lock is missing (it must be committed; build with --locked)"
fi
if [ -f recursion-zk/lrup-recursion/Cargo.lock ]; then
    check_lockfile recursion-zk/lrup-recursion/Cargo.lock
fi

# --- 2. manifests -----------------------------------------------------------------------

manifests=$(
    for dir in lrup recursion-zk/lrup-recursion; do
        [ -d "$dir" ] || continue
        find "$dir" \( -name target -o -name .git \) -prune -o -name Cargo.toml -type f -print
    done | sort
)

manifest_errors=$(
    # shellcheck disable=SC2086 # word splitting is intended (paths have no spaces)
    awk -v want="$P3_VERSION" -v q="'" -v fork="$FORK_CRATES" -v forkver="$FORK_CRATE_VERSION" '
        BEGIN { split(fork, f, " "); for (i in f) is_fork[f[i]] = 1 }
        function trim(s) { sub(/^[ \t]+/, "", s); sub(/[ \t]+$/, "", s); return s }
        function unquote(s) { gsub("^[\"" q "]|[\"" q "]$", "", s); return s }
        function report(at, msg) { printf "%s:%d: %s\n", file, at, msg }
        function check_ver(at, name, ver) {
            if (ver != "=" want)
                report(at, name " requirement \"" ver "\" is not exactly \"=" want "\"")
        }
        # spec: a version string ("...") or an inline table ({ ... }) of the entry.
        function check_dep(at, name, spec, in_patch,   ver) {
            if ((name in is_fork) && spec ~ /(^|[{ ,])path[ \t]*=[ \t]*"[^"]*Plonky3-recursion\//) {
                if (spec ~ /(^|[{ ,])git[ \t]*=/ || (spec ~ /(^|[{ ,])version[ \t]*=/ && spec !~ ("version[ \t]*=[ \t]*\"=?" forkver "\"")))
                    report(at, name " (fork crate) must be a plain path dependency into Plonky3-recursion/")
                return
            }
            if (spec ~ /^"/) { check_ver(at, name, unquote(spec)); return }
            if (spec ~ /(^|[{ ,])git[ \t]*=/) {
                report(at, name " is a git dependency (p3 must come from crates.io or the vendored path)")
                return
            }
            if (spec ~ /(^|[{ ,])workspace[ \t]*=[ \t]*true/) return
            if (match(spec, /(^|[{ ,])version[ \t]*=[ \t]*"[^"]*"/)) {
                ver = substr(spec, RSTART, RLENGTH)
                sub(/^.*version[ \t]*=[ \t]*"/, "", ver); sub(/"$/, "", ver)
                check_ver(at, name, ver)
                return
            }
            if (in_patch && spec ~ /(^|[{ ,])path[ \t]*=/) return
            report(at, name " has no version requirement (want \"=" want "\")")
        }
        function end_section(   d) {
            if (table_dep != "") check_dep(table_at, table_dep, "{ " table_spec " }", in_patch)
            for (d in dotted) check_dep(dotted_at[d], d, "{ " dotted[d] " }", in_patch)
            if (in_package && pkg_name ~ /^p3-/ && pkg_ver != "" && pkg_ver != want)
                report(pkg_at, "package " pkg_name " has version \"" pkg_ver "\", want \"" want "\"")
            delete dotted; delete dotted_at
            table_dep = ""; table_spec = ""; in_package = 0; pkg_name = ""; pkg_ver = ""
        }
        FNR == 1 { if (NR > 1) end_section(); section = ""; in_patch = 0; in_deps = 0; file = FILENAME }
        {
            line = $0
            sub(/[ \t]+#.*$/, "", line); sub(/^#.*$/, "", line)
            line = trim(line)
            if (line == "") next
        }
        line ~ /^\[/ {
            end_section()
            section = line; gsub(/^\[+|\]+$/, "", section); section = trim(section)
            gsub("[\"" q "]", "", section)
            in_patch = (section ~ /^patch\./)
            in_deps = in_patch || (section ~ /(^|\.)(dependencies|dev-dependencies|build-dependencies)$/)
            in_package = (section == "package")
            # [dependencies.p3-foo], [target.X.dev-dependencies.p3-foo], [patch.crates-io.p3-foo]
            if (match(section, /(dependencies|dev-dependencies|build-dependencies|patch\.[^.]+)\.[^.]+$/)) {
                table_dep = section; sub(/^.*\./, "", table_dep)
                if (table_dep !~ /^p3-/) table_dep = ""
                table_at = FNR; in_patch = (section ~ /^patch\./)
                in_deps = 0
            }
            next
        }
        {
            eq = index(line, "=")
            if (eq == 0) next
            key = unquote(trim(substr(line, 1, eq - 1)))
            val = trim(substr(line, eq + 1))
        }
        in_package {
            if (key == "name") { pkg_name = unquote(val); pkg_at = FNR }
            if (key == "version") pkg_ver = unquote(val)
            next
        }
        table_dep != "" { table_spec = table_spec ", " key " = " val; next }
        in_deps {
            name = key
            if (index(key, ".") > 0) {             # p3-foo.version = "...", p3-foo.workspace = true
                name = key; sub(/\..*$/, "", name)
                sub(/^[^.]*\./, "", key)
                if (name ~ /^p3-/) {
                    dotted[name] = dotted[name] ", " key " = " val
                    if (!(name in dotted_at)) dotted_at[name] = FNR
                }
                next
            }
            # Renamed: alias = { package = "p3-foo", ... }
            if (match(val, /package[ \t]*=[ \t]*"p3-[^"]*"/)) {
                name = substr(val, RSTART, RLENGTH); sub(/^package[ \t]*=[ \t]*"/, "", name); sub(/"$/, "", name)
            }
            if (name ~ /^p3-/) check_dep(FNR, name, val, in_patch)
        }
        END { end_section() }
    ' $manifests
)

nmanifests=$(printf '%s\n' "$manifests" | grep -c . || true)
if [ -n "$manifest_errors" ]; then
    printf '%s\n' "$manifest_errors" | sed 's/^/FAIL: /' >&2
    status=1
else
    ok "$nmanifests Cargo.toml files: every p3-* requirement is exactly =$P3_VERSION"
fi

# --- 3. Plonky3-recursion gitlink -------------------------------------------------------

entry=$(git ls-files -s -- "$SUBMODULE_PATH" 2>/dev/null || true)
mode=${entry%% *}
rest=${entry#* }
gitlink=${rest%% *}
if [ -z "$entry" ]; then
    fail "$SUBMODULE_PATH: no index entry (not a git checkout, or the submodule was removed)"
elif [ "$mode" != 160000 ]; then
    fail "$SUBMODULE_PATH: index entry has mode $mode, not a submodule gitlink (160000)"
elif [ "$gitlink" != "$PLONKY3_RECURSION_COMMIT" ]; then
    fail "$SUBMODULE_PATH: gitlink is $gitlink, expected $PLONKY3_RECURSION_COMMIT." \
        "If the fork advanced on purpose, bump PLONKY3_RECURSION_COMMIT in $0 and spec-v4 §7" \
        "in the same commit."
else
    ok "$SUBMODULE_PATH: gitlink is $PLONKY3_RECURSION_COMMIT"
    # The checkout is advisory only: CI checks out without submodules.
    if head=$(git -C "$SUBMODULE_PATH" rev-parse -q --verify HEAD 2>/dev/null) &&
        [ "$(git -C "$SUBMODULE_PATH" rev-parse --show-toplevel 2>/dev/null)" = "$(pwd)/$SUBMODULE_PATH" ] &&
        [ "$head" != "$PLONKY3_RECURSION_COMMIT" ]; then
        printf 'warn: %s is checked out at %s, not the pinned commit (git submodule update)\n' \
            "$SUBMODULE_PATH" "$head" >&2
    fi
fi

if [ "$status" -ne 0 ]; then
    printf 'check-pins: FAILED\n' >&2
else
    printf 'check-pins: all pins hold\n'
fi
exit "$status"
