#!/usr/bin/env python3
"""Check the axioms of the main theorems of one theory (standard library only; run `lake build` first).

Usage: python3 scripts/check-axioms.py theory      theories: phi44 phi44ep sigma-model yang-mills kpz-2d

For each `comparator.json` the theorems which it names are imported from its Solution, and Lean is asked for their axioms
with `#print axioms`. Every theorem must be reported, with no axiom other than `propext`, `Classical.choice` and
`Quot.sound`. The Solutions are read in separate processes, because they may declare the same auxiliary names.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
THEORIES = json.loads((REPO / "scripts" / "theories.json").read_text(encoding="utf-8"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(path: Path, names: list[str], lake: Path) -> bool:
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=lake, capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = {m[1]: {a.strip() for a in m[2].split(",") if a.strip()}
             for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)}
    found.update({m[1]: set() for m in re.finditer(r"'([^']+)' does not depend on any axioms", out)})
    good = run.returncode == 0 and bool(names)
    for name in names:
        passed = name in found and found[name] <= ALLOWED
        good &= passed
        print("ok  " if passed else "FAIL", name, sorted(found[name]) if name in found else "not reported")
    if run.returncode:
        print(out)
    return good


def main() -> int:
    data = THEORIES[sys.argv[1]]
    configs = sorted((REPO / data["comparators"]).glob("*/comparator.json"))
    good = bool(configs)
    for config in configs:
        info = json.loads(config.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Probe.lean"
            file.write_text(f"import {info['solution_module']}\n" + "".join(f"#print axioms {n}\n" for n in info["theorem_names"]),
                            encoding="utf-8")
            good &= check(file, info["theorem_names"], REPO / data["lake"])
    print("check-axioms:", "PASS" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
