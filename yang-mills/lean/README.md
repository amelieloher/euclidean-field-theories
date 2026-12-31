# Four-dimensional lattice Yang–Mills theory: the Lean library

[Guide to the theory](../README.md) · [Correspondence with the paper](docs/correspondence.md) · [Differences from the paper](docs/differences.md)

This page describes three folders, which together contain proofs in Lean 4 of the theorems of the [paper](../paper/weak-coupling-flow.pdf).

- [`lean`](.), this folder, proves the paper from its two axioms. It has about 665,000 lines, and it uses only [Mathlib](https://github.com/leanprover-community/mathlib4).
- [`bridge`](../bridge) proves the two axioms, in the form in which Lean uses them. It has about 25,000 lines, and it uses the public [Lean construction of four-dimensional Yang–Mills theory](https://github.com/yang-mills-group/OpenAI-YM-20261028) by OpenAI.
- [`comparator`](../comparator) contains the statements in a form which can be read without the library.

So the final theorems do not assume that such averages exist.

## What is proved, and where to read it

A *challenge file* states a theorem using only Mathlib, and it contains every definition which is needed.

| Theorem | Statement | Proof |
|---|---|---|
| A: the correlation length | [`TheoremA/Challenge.lean`](../comparator/Comparator/TheoremA/Challenge.lean) | [`YMFlowBridge.theoremA`](../bridge/YMFlowBridge/TheoremA.lean) |
| A–F, Corollaries 1.1 and 4.8, and the two axioms | [`Main/Challenge.lean`](../comparator/Comparator/Main/Challenge.lean) | [`Main/Solution.lean`](../comparator/Comparator/Main/Solution.lean) |

A reader who wants to read one file should take the first, which has about 500 lines. The second has about 3,200 lines, most of them definitions. Inside the library, the printed forms of the theorems are in [`Main.lean`](YMFlow/Paper/Defs/Main.lean):

| Theorem | Statement | Main step of the proof |
|---|---|---|
| A: the correlation length | `TheoremAAt` | [`M2/Proofs/TheoremA.lean`](YMFlow/M2/Proofs/TheoremA.lean) |
| B: the coarse-grained energy | `MaxwellFlowAt` | [`TheoremB.lean`](YMFlow/M2/Proofs/TheoremB.lean) |
| C: the flow of the coupling | `FlowAt` | [`TheoremC.lean`](YMFlow/M2/Proofs/TheoremC.lean) |
| Corollary 1.1: the coupling at a scale | `ClockAt` | [`Clock.lean`](YMFlow/M2/Proofs/Clock.lean) |
| D: typical fields | `TypicalAt` | [`M456/Proofs/TheoremD.lean`](YMFlow/M456/Proofs/TheoremD.lean) |
| E: the energy of a cube | `CubeEnergyAt` | [`M456/Proofs/TheoremE.lean`](YMFlow/M456/Proofs/TheoremE.lean) |
| F: expansion to every order | `ExpansionAt` | [`TheoremF.lean`](YMFlow/M2/Proofs/TheoremF.lean) |
| the coefficient of the second order | in Theorem C | [`M3`](YMFlow/M3) |

A challenge file ends with a theorem whose proof is left open on purpose. The file `Solution.lean` next to it proves the same theorem from the library. The *comparator*, a program which belongs to Lean, checks that the two theorems are the same. The other challenges state the main steps separately: `M1` to `M6` for the parts of the library, and `Bridge` for the two axioms.

There is one theorem which is not in the paper. [`TheoremM1`](../comparator/Comparator/TheoremM1/Challenge.lean) gives a lower bound for the correlation length with the right exponent up to a factor $1-\eta$. It is weaker than Theorem A, and it was proved first.

## How the two axioms are used

The paper assumes that the field can be averaged over blocks (Axiom 1), and that the energy of the averaged field stays close to an admissible one (Axiom 2). In Lean these two properties, in a slightly different form, are the fields of a structure, [`Construction`](YMFlow/Defs/Construction.lean). The library proves every theorem for every `K : Construction N ε`. The bridge then proves that such a `K` exists, for all $N\geq2$ and $0\lt\varepsilon\leq\frac14$. This is the statement [`Bridge.T11`](../bridge/YMFlowBridge/Assembly.lean).

## Differences from the paper

The page on [differences](docs/differences.md) has the complete list for the main theorems. The most important points are these.

- The correlation length is defined by quotients of correlations, and not by the spectrum of an operator. The library proves that the two definitions agree for the measures of Theorem A.
- In the joint statement of Theorems A to F the constants may depend on the construction, and not only on $N$. In the separate statement of Theorem A they depend only on $N$, as in the paper.
- One lemma of the paper is not formalized, [Lemma 13.2](docs/correspondence.md). It shows that the cube in Theorem D cannot be replaced by a torus, and nothing uses it.

## How to check it

One needs [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and Python. The comparator needs Linux and [bubblewrap](https://github.com/containers/bubblewrap), with the right to create user namespaces.

```bash
git clone https://github.com/amelieloher/euclidean-field-theories
cd euclidean-field-theories/yang-mills/bridge
lake exe cache get                                # Mathlib, already compiled
lake build YMFlow YMFlowBridge YMFlowComparator   # everything, with the construction
cd ../..
python3 scripts/check-sources.py yang-mills
python3 scripts/check-axioms.py yang-mills
scripts/verify-comparator.sh yang-mills M1 M2 M3 M4 M5 M6
```

The construction has about 9,500 files of its own, which are built too. To build only the proof of the paper from its axioms, one runs `lake build YMFlow` in the folder `lean`.

The first script searches the sources of these folders for unproved statements, new axioms and options which weaken Lean. Only the open proofs of the challenge files are allowed. The second asks Lean for the axioms behind the main theorems. Only the three standard ones may occur: `propext`, `Classical.choice` and `Quot.sound`. The third runs the comparator, and it checks the proofs once more with Lean's kernel and with two independent kernels, NanoDa and con-ron. The [workflow](../../.github/workflows/yang-mills.yml) of this folder does the same on GitHub.

**Memory.** The comparators `Bridge`, `Main`, `TheoremA` and `TheoremM1` contain the whole construction. They need about 34 GB of memory. This is more than the machines of GitHub have, so they are not part of the workflow.

What no program can check is whether the formal statements say what the paper says. For this one has to read them.

## How it is organized

| Folder | Contents |
|---|---|
| [`YMFlow/Defs`](YMFlow/Defs), [`YMFlow/Paper/Defs`](YMFlow/Paper/Defs) | the model, admissible energies, the flow, the forms of the main theorems |
| [`YMFlow/M1`](YMFlow/M1) | one step of coarse-graining, large fields, the first bound for the correlation length |
| [`YMFlow/M2`](YMFlow/M2) | the flow: Theorems A, B, C and F, with the coefficient of the second order still a number |
| [`YMFlow/M3`](YMFlow/M3) | this number is $\frac{51}{121}$ |
| [`YMFlow/M456`](YMFlow/M456) | the coarse-grained matrix, Theorems D and E |
| [`YMFlow/Lib`](YMFlow/Lib) | results which several parts use: Haar measure, resolvents, graphs, Gaussian integrals |
| [`bridge/YMFlowBridge`](../bridge/YMFlowBridge) | the two axioms, and the final theorems |
| [`bridge/Formal`](../bridge/Formal) | helper files on the special unitary groups and on the construction |

In the comments, a reference such as `04-energy.tex:177` or `04:177` is a line of a [section of the paper](../paper/sections). The part `M1` was written from separate notes with more details. References such as `note:418` are lines of these notes, which are not included here; the [table of correspondence](docs/correspondence.md) gives the places in the paper.

**Versions.** This library uses Lean 4.32.0 and an older Mathlib than the other four, because the construction does. The comparator belongs to Lean only since a later version. For this library the script therefore exports the statements and the proofs with [lean4export](https://github.com/leanprover/lean4export), the official exporter, and the comparator of Lean 4.35 judges the exports. The script downloads both programs.

**Credits.** The construction is by OpenAI, and it is licensed under the Apache License 2.0; see its [license and notice](../bridge/Formal/upstream).

The code in these folders is licensed under the [Apache License 2.0](LICENSE).
