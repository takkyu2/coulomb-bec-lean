#!/usr/bin/env bash
# Clean build, axiom, type, static metadata, and independent constant checks.
# Run scripts/compare.sh separately for dual-kernel Lake Comparator verification.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${VERIFY_JOBS:-1}"
export LEAN_IMPORT_WORKERS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SRC_PATH
lean --version
lake --version
python3 -B scripts/check.py --manifest
mkdir -p .lake/audit
lake build Solution Challenge
lake env lean -j1 Axioms.lean | tee .lake/audit/axioms.txt
cmp docs/verification/axioms.log .lake/audit/axioms.txt
python3 -B scripts/check_types.py
python3 -I -B -S scripts/constants.py --terms 130 --digits 24 > .lake/audit/constants.out
cmp docs/constants.out .lake/audit/constants.out
args=(--axioms .lake/audit/axioms.txt)
if [[ -n "${PALOMAR_SUBMISSION:-}" ]]; then
  args+=(--palomar "$PALOMAR_SUBMISSION")
fi
python3 -B scripts/check.py "${args[@]}"
