#!/usr/bin/env bash
set -euo pipefail

# Cross-platform 8-gate clean-room verifier for VerifyChannelTriadic (zero grep)
# Usage: ./verify_all.sh [TOOLS_DIR]
# Requires: Lean 4 v4.33.1 (via elan) and Python 3.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLS_DIR="${1:-$ROOT_DIR/tools}"
PYTHON_BIN="${PYTHON_BIN:-python3}"
if ! command -v "$PYTHON_BIN" >/dev/null 2>&1; then
  PYTHON_BIN="python"
fi

cd "$ROOT_DIR"
mkdir -p out

check_line() {
  "$PYTHON_BIN" -I - "$1" "$2" <<'PY'
import pathlib, sys
lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
target = sys.argv[2]
if target not in lines:
    print(f"FAIL: expected exact line not found in {sys.argv[1]}: {target}", file=sys.stderr)
    sys.exit(1)
PY
}

check_substr_count() {
  "$PYTHON_BIN" -I - "$1" "$2" "$3" <<'PY'
import pathlib, sys
lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
needle = sys.argv[2]
expected = int(sys.argv[3])
actual = sum(1 for line in lines if needle in line)
if actual != expected:
    print(f"FAIL: expected {expected} occurrences of {needle!r} in {sys.argv[1]}, got {actual}", file=sys.stderr)
    sys.exit(1)
PY
}

echo "=== Clean-room 8-gate audit (zero grep; root: $ROOT_DIR, tools: $TOOLS_DIR) ==="

# Gate 0: Verify immutable source/audit hashes against MANIFEST_SHA256.txt (if present)
if [ -f "MANIFEST_SHA256.txt" ]; then
  echo "[Gate 0] Checking immutable source & audit SHA-256 hashes..."
  "$PYTHON_BIN" -I - <<'PY'
import hashlib, pathlib, sys
root = pathlib.Path(".")
immutable = {
    "lean-toolchain",
    "lakefile.toml",
    "AuditChannelTriadic.lean",
    "AuditControl.lean",
    "NatOpsControl.lean",
    "RefereeCheck.lean",
    "AuditClosure.lean",
    "ChannelTriadic/Core.lean",
    "ChannelTriadic/ChannelGraph.lean",
    "ChannelTriadic/TriadicChannel21.lean",
}
expected = {}
for line in (root / "MANIFEST_SHA256.txt").read_text(encoding="utf-8").splitlines():
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    parts = line.split()
    if len(parts) >= 4:
        expected[parts[-1]] = parts[0].lower()
missing = [p for p in sorted(immutable) if p not in expected]
if missing:
    print("FAIL: missing from MANIFEST_SHA256.txt:", missing)
    sys.exit(1)
for rel in sorted(immutable):
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest().lower()
    if actual != expected[rel]:
        print(f"FAIL: SHA-256 mismatch on {rel}\n  expected: {expected[rel]}\n  actual:   {actual}")
        sys.exit(1)
print(f"PASS: all {len(immutable)} immutable source/audit files match MANIFEST_SHA256.txt")
PY
fi

# Gate 1: Fresh clean-room lake build -v
echo "[Gate 1] Deleting .lake and running fresh lake build -v..."
rm -rf .lake lake-manifest.json
TS_UTC="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"
{
  echo "=== lake build -v (fresh: no .lake existed), UTC $TS_UTC"
  lake --version
  lake build -v
  echo "lake build exit $?"
} > out/01_build.txt 2>&1
check_line out/01_build.txt "lake build exit 0"

# Gate 2: Per-module diagnostics
echo "[Gate 2] Checking per-module diagnostics..."
MOD_FILES=(
  "ChannelTriadic/Core.lean"
  "ChannelTriadic/ChannelGraph.lean"
  "ChannelTriadic/TriadicChannel21.lean"
)
: > out/02_diagnostics.txt
for f in "${MOD_FILES[@]}"; do
  {
    echo "=== lake env lean $f"
    DIAG="$(lake env lean "$f" 2>&1)"
    RC=$?
    if [ -n "$DIAG" ]; then
      echo "$DIAG"
      echo "FAIL: unexpected diagnostic in $f" >&2
      exit 1
    fi
    echo "exit $RC"
  } >> out/02_diagnostics.txt
done

# Gate 3: Kernel collectAxioms across every constant
echo "[Gate 3] Running kernel collectAxioms audit..."
{
  echo "=== lake env lean AuditChannelTriadic.lean"
  lake env lean AuditChannelTriadic.lean 2>&1
  echo "exit $?"
} > out/03_kernel_audit.txt
cat out/03_kernel_audit.txt
check_line out/03_kernel_audit.txt "TOTAL: 467 constants, with axioms: 0"
check_line out/03_kernel_audit.txt "exit 0"

# Gate 4: Kernel positive control
echo "[Gate 4] Running kernel positive control..."
{
  echo "=== lake env lean AuditControl.lean"
  lake env lean AuditControl.lean 2>&1
  echo "exit $?"
} > out/04_kernel_control.txt
check_line out/04_kernel_control.txt "control Classical.em: #[propext, Classical.choice, Quot.sound]"
check_line out/04_kernel_control.txt "control funext: #[Quot.sound]"
check_line out/04_kernel_control.txt "control Nat.add_right_cancel: #[propext]"

# Gate 5: Lexical hygiene selftest + scan
echo "[Gate 5] Running lexical hygiene selftest and module scan..."
{
  echo "=== zero_axiom_hygiene.py --selftest"
  "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_hygiene.py" --selftest 2>&1
  echo "exit $?"
  echo "=== zero_axiom_hygiene.py on ChannelTriadic (3 modules) + audit/referee files"
  set +e
  "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_hygiene.py" \
    "${MOD_FILES[@]}" AuditChannelTriadic.lean RefereeCheck.lean AuditControl.lean 2>&1
  echo "exit $?"
  set -e
} > out/05_lexical.txt
check_line out/05_lexical.txt "selftest: PASS (14 hits, 14 expected)"
"$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_hygiene.py" "${MOD_FILES[@]}" AuditChannelTriadic.lean RefereeCheck.lean >/dev/null

# Gate 6: Kernel Expr NatOps positive control + all 3 modules (no --allow)
echo "[Gate 6] Running kernel Expr NatOps audit..."
lake build NatOpsControl >/dev/null 2>&1
MOD_NAMES=(
  "ChannelTriadic.Core"
  "ChannelTriadic.ChannelGraph"
  "ChannelTriadic.TriadicChannel21"
)
{
  echo "=== positive control: NatOpsControl (must flag sampleNatSub)"
  set +e
  "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_natops.py" "$ROOT_DIR" NatOpsControl 2>&1
  RC_CTRL=$?
  echo "exit $RC_CTRL"
  set -e
  if [ "$RC_CTRL" -ne 1 ]; then
    echo "FAIL: NatOpsControl did not exit 1" >&2
    exit 1
  fi
  for m in "${MOD_NAMES[@]}"; do
    echo "=== $m, no --allow"
    "$PYTHON_BIN" -I "$TOOLS_DIR/zero_axiom_natops.py" "$ROOT_DIR" "$m" 2>&1
    echo "exit $?"
  done
} > out/06_natops.txt
check_substr_count out/06_natops.txt "HIT      NatOpsControl.sampleNatSub Nat-operator HSub.hSub" 1

# Gate 7: Stock-Lean zero-trust kernel replay (RefereeCheck.lean)
echo "[Gate 7] Running stock-Lean zero-trust replay (RefereeCheck.lean --trust=0)..."
{
  echo "=== lake env lean --trust=0 RefereeCheck.lean"
  lake env lean --trust=0 RefereeCheck.lean 2>&1
  echo "exit $?"
} > out/07_referee_check.txt
check_substr_count out/07_referee_check.txt "does not depend on any axioms" 21

# Gate 8: Full transitive dependency & NatOps closure audit (AuditClosure.lean)
echo "[Gate 8] Running full transitive dependency & NatOps closure audit..."
{
  echo "=== lake env lean AuditClosure.lean"
  lake env lean AuditClosure.lean 2>&1
  echo "exit $?"
} > out/08_transitive_closure.txt
check_line out/08_transitive_closure.txt "TARGET_CONSTANTS: 467"
check_line out/08_transitive_closure.txt "TRANSITIVE_AXIOM_HITS: 0"
check_line out/08_transitive_closure.txt "TRANSITIVE_NATOP_HITS: 0"

echo "=== ALL 8 CLEAN-ROOM GATES PASSED (467 target / 598 transitive consts, 0 axioms, 0 transitive NatOps, 0 lexical hits, zero grep) ==="
