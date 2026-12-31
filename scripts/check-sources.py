#!/usr/bin/env python3
"""Check the Lean sources of one theory or of all (standard library only; no build is needed).

Usage: python3 scripts/check-sources.py [theory ...]      theories: phi44 phi44ep sigma-model yang-mills kpz-2d

* No `sorry`, `sorryAx`, `admit`, `stop`, `axiom`, `native_decide`, `debug.skipKernelTC`, `implemented_by`, `unsafe` or
  `#exit` in code. Comments and strings are ignored. The exemption is one `sorry` for each theorem of a
  `Challenge.lean`, where the theorems are stated without their proofs.
* Each `comparator.json` names its Challenge and Solution, permits only the three standard axioms, and names theorems
  which both files declare. No file imports a Challenge.
* There are no symbolic links.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
THEORIES = json.loads((REPO / "scripts" / "theories.json").read_text(encoding="utf-8"))
FORBIDDEN = re.compile(
    r"(?<![\w.'])(sorry|sorryAx|admit|axiom|native_decide|debug\.skipKernelTC|implemented_by|unsafe)"
    r"(?![\w'])|#exit\b|(?m:^[ \t]*stop[ \t]*$)")
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def code_only(text: str) -> str:
    """The text with comments and strings removed."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif text[i] == "r" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'.")) and (m := RAW.match(text, i)):
            j = text.find('"' + m[1], m.end())
            i = n if j < 0 else j + 1 + len(m[1])
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif text[i] == "'" and (m := CHAR.match(text, i)) and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'")):
            i = m.end()
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def check(theory: str) -> bool:
    data, errors, files = THEORIES[theory], [], []
    for top in data["sources"]:
        for path in sorted((REPO / top).rglob("*")):
            if ".lake" in path.parts:
                continue
            if path.is_symlink():
                errors.append(f"{path.relative_to(REPO)}: symbolic link")
            elif path.suffix == ".lean":
                files.append(path)
    configs = sorted((REPO / data["comparators"]).glob("*/comparator.json"))
    stated = {(c.parent / "Challenge.lean").relative_to(REPO).as_posix(): len(json.loads(c.read_text(encoding="utf-8"))["theorem_names"]) for c in configs}
    code = {p.relative_to(REPO).as_posix(): code_only(p.read_text(encoding="utf-8")) for p in files}
    for name, text in code.items():
        hits = [m[0] for m in FORBIDDEN.finditer(text)]
        allowed = ["sorry"] * stated.get(name, 0)
        if hits != allowed:
            errors.append(f"{name}: found {hits}, allowed {allowed}")
        for module in re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", text):
            if module.endswith(".Challenge"):
                errors.append(f"{name}: imports {module}")
    if not configs:
        errors.append("no comparator configuration found")
    prefix = Path(data["comparators"]).name
    for config in configs:
        info, key = json.loads(config.read_text(encoding="utf-8")), config.parent.name
        if (info["challenge_module"], info["solution_module"]) != (f"{prefix}.{key}.Challenge", f"{prefix}.{key}.Solution"):
            errors.append(f"{key}: unexpected module names")
        if set(info["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
            errors.append(f"{key}: unexpected permitted axioms")
        if not info["theorem_names"]:
            errors.append(f"{key}: no theorem named")
        for full in info["theorem_names"]:
            for role in ("Challenge", "Solution"):
                if not re.search(rf"(?m)^(?:public )?theorem {re.escape(full.split('.')[-1])}\b", code[f"{data['comparators']}/{key}/{role}.lean"]):
                    errors.append(f"{key}/{role}.lean does not declare {full}")
    for error in errors:
        print("FAIL", error)
    print(f"check-sources {theory}: {'FAIL' if errors else 'PASS'} ({len(files)} files, {len(configs)} comparators)")
    return not errors


if __name__ == "__main__":
    sys.exit(0 if all([check(t) for t in sys.argv[1:] or THEORIES]) else 1)
