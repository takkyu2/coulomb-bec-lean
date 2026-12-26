#!/usr/bin/env python3
"""Print complete types and compare level parameter names in separate environments."""
import difflib
import json
from pathlib import Path
import re
import subprocess

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
names = cfg["theorem_names"] + cfg.get("definition_names", [])
assert names and len(names) == len(set(names))
defs = ["CoulombBEC." + ("Box." if n in {"volume", "density"} else "") + n for n in re.findall(
    r"^(?:def|abbrev) ([\w.]+)", Path("Challenge.lean").read_text(encoding="utf-8"), re.MULTILINE)]
structures = ["CoulombBEC." + n for n in re.findall(
    r"^structure (\w+) ", Path("Challenge.lean").read_text(encoding="utf-8"), re.MULTILINE)]
assert structures == ["CoulombBEC.Box"]
box_decls = ["CoulombBEC.Box" + s for s in ("", ".mk", ".rec", ".N", ".side", ".particles", ".side_pos")]
names.extend(defs + box_decls)
assert len(names) == len(set(names))
script = """
open Lean Elab Command
set_option pp.all true
run_cmd do
  let env ← getEnv
  for name in [""" + ", ".join("`" + n for n in names) + """] do
    let some info := env.find? name | throwError "missing"
    logInfo m!"{name} {info.levelParams} {hash info.type} {info.type}"
    if let .defnInfo d := info then
      let height := match d.hints with
        | .regular n => toString n
        | .abbrev => "abbrev"
        | .opaque => "opaque"
      logInfo m!"def {name} {height} {hash d.value} {d.value}"
"""
root = Path(".lake/audit")
root.mkdir(parents=True, exist_ok=True)
results = []
for mod in [cfg["challenge_module"], cfg["solution_module"]]:
    p = subprocess.run(["lake", "env", "lean", "-j1", "--stdin"],
                       input="import " + mod + "\n" + script, text=True, capture_output=True)
    if p.returncode:
        raise SystemExit(p.stdout + p.stderr)
    (root / (mod + ".types")).write_text(p.stdout, encoding="utf-8")
    results.append(p.stdout.splitlines(keepends=True))
if results[0] != results[1]:
    print("".join(difflib.unified_diff(*results))[:3500])
    raise SystemExit("Type comparison failed")
for n in names:
    if not any(line.startswith(n + " ") for line in results[0]):
        raise SystemExit("Missing " + n)
print("Full type printouts and universe parameters agree for", len(names),
      "declarations including", len(defs), "definitions and", len(box_decls),
      "structure declarations")
