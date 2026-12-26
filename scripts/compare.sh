#!/usr/bin/env bash
# Run Lake Comparator with both con-ron and Lean's default kernel on the same export.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SRC_PATH
: "${CON_RON:?set CON_RON to the path of the pinned con-ron binary}"
if [[ -n "${CON_RON_SHA256:-}" ]]; then
  echo "$CON_RON_SHA256  $CON_RON" | sha256sum -c -
fi
mkdir -p .lake/audit
install -m 755 "$CON_RON" .lake/audit/con-ron
tmp_cfg="$PWD/.lake/audit/local.json"
trap 'rm -f "$tmp_cfg"' EXIT
python3 -B - <<'PY'
import json
from pathlib import Path

c = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
assert set(c) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
assert "external_kernels" not in c
assert c["theorem_names"] and c["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
c["external_kernels"] = {"con-ron": [str(Path(".lake/audit/con-ron").resolve()), "--jobs=2", "--verified"]}
Path(".lake/audit/local.json").write_text(json.dumps(c), encoding="utf-8")
PY
lake comparator --config "$tmp_cfg"
