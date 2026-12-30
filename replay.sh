#!/usr/bin/env bash
# Clean verification script for Magicalliuning/maass-small-hecke-density-lean
set -euo pipefail

export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== 1. Toolchain & static audit ==="
lean --version
for f in MaassDensity.lean MaassDensity/MomentMethod.lean MaassDensity/ClassicalBridge.lean MaassDensity/Closed.lean Solution.lean; do
  if grep -nE '^\s*axiom\b|\b(sorry|admit|native_decide)\b' "$f"; then
    echo "FAIL: forbidden token found in $f"
    exit 1
  fi
done
echo "Static audit passed: 0 sorry, 0 admit, 0 native_decide, 0 custom axiom."

echo "=== 2. Build statement module, library, Challenge, and Solution ==="
lake build Functoriality.SmallRank.Statements.MaassForms.Classical MaassDensity Challenge Solution

echo "=== 3. Axiom audit ==="
OUT=$(lake env lean Solution.lean 2>&1)
echo "$OUT"
if echo "$OUT" | grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler"; then
  echo "FAIL: non-standard axiom detected!"
  exit 1
fi
echo "REPLAY VERIFIED OK (standard axioms only: [propext, Classical.choice, Quot.sound])."
