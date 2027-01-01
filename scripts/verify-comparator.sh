#!/usr/bin/env bash
# Check the comparators of one theory: the theorem of each Solution.lean must have exactly the type stated in its Challenge.lean, every
# definition behind it must be the same in both files, only propext, Classical.choice and Quot.sound may occur, and the proof is replayed
# by Lean's kernel and by two independent kernels (NanoDa and con-ron). All programs belong to the toolchain of the project; bubblewrap
# (bwrap) must be installed and allowed to create user namespaces.
# Yang-Mills uses Lean 4.32.0, which does not contain the comparator yet. For it the script exports the two files with lean4export, the official
# exporter, built for Lean 4.32.0, and gives the exports to the comparator of Lean 4.35. It downloads both programs into .lake/ and with elan.
# Usage, after the build: scripts/verify-comparator.sh THEORY [KEY ...]      theories: phi44 phi44ep sigma-model yang-mills kpz-2d
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd); theory=${1:?usage: verify-comparator.sh THEORY [KEY ...]}; shift
read -r lake comparators < <(python3 -c "import json,sys; d=json.load(open(sys.argv[1]))[sys.argv[2]]; print(d['lake'], d['comparators'])" "$repo/scripts/theories.json" "$theory")
cd "$repo/$lake"
for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null 2>&1 || { echo "error: $command is required" >&2; exit 1; }
done
prefix=$(lean --print-prefix); exporter=
if [ ! -x "$prefix/bin/leanexport" ]; then
  exporter=$repo/.lake/lean4export; judge=$repo/.lake/judge; revision=4e7915201d3f9f04470d9eae002fa695f7cdc589   # tag v4.32.0
  cmp -s lean-toolchain <(echo leanprover/lean4:v4.32.0) || { echo "error: no exporter is known for $(cat lean-toolchain)" >&2; exit 1; }
  [ -d "$exporter" ] || git clone -q https://github.com/leanprover/lean4export "$exporter"
  git -C "$exporter" checkout -q "$revision"; (cd "$exporter" && lake build lean4export)
  exporter=$exporter/.lake/build/bin/lean4export
  # `lake comparator` starts in a Lake project. This one is empty.
  mkdir -p "$judge"; echo leanprover/lean4:v4.35.0-rc2 > "$judge/lean-toolchain"; echo 'name = "judge"' > "$judge/lakefile.toml"
  echo '{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [], "name": "judge", "lakeDir": ".lake"}' > "$judge/lake-manifest.json"
  prefix=$(elan run --install leanprover/lean4:v4.35.0-rc2 lean --print-prefix)
fi
for tool in leanexport nanoda_bin con-ron; do
  [ -x "$prefix/bin/$tool" ] || { echo "error: the toolchain does not contain $tool" >&2; exit 1; }
done
keys=("$@"); [ ${#keys[@]} -gt 0 ] || keys=($(cd "$repo/$comparators" && ls -d */comparator.json | cut -d/ -f1))
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX"); trap 'rm -f "$config" "$config.challenge" "$config.solution"' EXIT
# What the comparator exports besides the theorems: the axioms, and the constants which the kernel knows.
builtin="propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind Nat Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq
  Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Char Char.ofNat String String.mk String.ofList List eagerReduce optParam
  autoParam semiOutParam outParam"
for key in "${keys[@]}"; do
  python3 - "$repo/$comparators/$key/comparator.json" "$config" "$prefix" <<'PY'
import json, sys
source, target, prefix = sys.argv[1:]
data = json.load(open(source, encoding="utf-8"))
data.pop("enable_nanoda", None)
# With more than two workers con-ron needs over 16 GB for the largest of these proofs.
data["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron", "--jobs=2"]}
json.dump(data, open(target, "w", encoding="utf-8"), indent=2)
PY
  if [ -z "$exporter" ]; then
    lake comparator --config "$config"
  else
    read -r challenge solution names < <(python3 -c "import json,sys; d=json.load(open(sys.argv[1]))
print(d['challenge_module'], d['solution_module'], *d['theorem_names'], *d['definition_names'])" "$config")
    echo "Exporting $challenge and $solution"
    lake env "$exporter" "$challenge" -- $names $builtin > "$config.challenge"
    lake env "$exporter" "$solution" -- $names $builtin > "$config.solution"
    (cd "$judge" && "$prefix/bin/lake" comparator --config "$config" --challenge-from-export "$config.challenge" --solution-from-export "$config.solution")
    rm -f "$config.challenge" "$config.solution"
  fi
  echo "COMPARATOR PASSED $key"
done
