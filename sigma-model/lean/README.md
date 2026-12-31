# The two-dimensional O(n) model: the Lean library

[Guide to the theory](../README.md) · [Correspondence with the papers](docs/correspondence.md) · [Differences from the papers](docs/differences.md)

This folder contains proofs in Lean 4 of all numbered results of the two papers, on [stiffness, mobility and mass](../paper-stiffness/on-model-stiffness-mobility-mass.pdf) and on the [relaxation time](../paper-relaxation/on-model-relaxation-time.pdf), with everything they use. The library has about 1,830,000 lines. It uses [Mathlib](https://github.com/leanprover-community/mathlib4) and, in some proofs, two other public libraries, [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess). No statement and no definition depends on these two.

## What is proved, and where to read it

One can read the main theorems without reading the library. Two *challenge files*, one for each paper, state them. These files use only Mathlib, and they contain every definition which is needed.

| Theorem | Statement | Proof in the library |
|---|---|---|
| **First paper** | [`Stiffness/Challenge.lean`](Comparator/Stiffness/Challenge.lean) | |
| A: mass and pressure | `TheoremA` | [`TheoremA.proof`](SigmaModel/Proofs/Main/Closed/TheoremA.lean) |
| B: stiffness | `TheoremB` | [`TheoremB.proof`](SigmaModel/Proofs/Main/Closed/TheoremB.lean) |
| B, in a simpler form | `TheoremBLight` | [`TheoremB.lightProof`](SigmaModel/Proofs/Main/Closed/TheoremBLight.lean) |
| C: the cost of a rotation | `TheoremC` | [`TheoremC.proof`](SigmaModel/Proofs/Main/Closed/TheoremC.lean) |
| D: mobility | `TheoremD` | [`TheoremD.proof`](SigmaModel/Proofs/Main/Closed/TheoremD.lean) |
| E: slow observables | `TheoremE` | [`TheoremE.proof`](SigmaModel/Proofs/Main/Closed/TheoremE.lean) |
| F: correlations of the spins | `TheoremF` | [`TheoremF.proof`](SigmaModel/Proofs/Main/Closed/TheoremF.lean) |
| G: the field below the correlation length | `TheoremG` | [`TheoremG.proof`](SigmaModel/Proofs/Main/Closed/TheoremG.lean) |
| **Second paper** | [`Relaxation/Challenge.lean`](Comparator/Relaxation/Challenge.lean) | |
| A: the relaxation time | `TheoremGap` | [`TheoremGap.proof`](SigmaModel/Proofs/Gap/Assembled/Closed/TheoremGap.lean) |
| B: the range of the operator | `TheoremRange` | [`TheoremRange.proof`](SigmaModel/Proofs/Range/Assembled/Closed/TheoremRange.lean) |
| C: correlations of a spin in time | `TheoremTime` | [`TheoremTime.proof`](SigmaModel/Proofs/Range/Assembled/Closed/TheoremTime.lean) |

A challenge file ends with one theorem, called `main`, whose proof is left open on purpose. The file `Solution.lean` next to it proves the same theorem from the library. The *comparator*, a program which belongs to Lean, checks that the two theorems are the same.

Two results of the introductions are not in the challenges: the convergence of the fields in the local topology, [`FieldLocalConvergence`](SigmaModel/Statements/FieldLocal/Convergence.lean), and the slow spin wave, [`SlowSpinWave`](SigmaModel/Statements/Range/SlowWave.lean). All other results are in the [table of correspondence](docs/correspondence.md).

## Differences from the papers

The statements in Lean are in general those of the papers, or stronger. Four points are important if one compares them.

- *Sufficiently large* is always written out, with the order in which the constants are chosen.
- The remaining stiffness $B(r)$ is any number which solves its equation and is at least $\frac1{2\pi}$. There is at most one. It exists as long as $r$ is at most a fixed fraction of $r_\beta$.
- Theorem B of the first paper has a long definition, that of an available sequence of stiffnesses. The library also contains a simpler form of the theorem, with an exponential estimate in its place. It is weaker, and it is easier to read.
- Theorem G contains more than in print: the stationary process exists on every torus, and the rates of convergence are part of the statement.

The page on [differences](docs/differences.md) has the complete list for the main theorems. For quite a few lemmas the proof in Lean is not the printed one, although the statement is the same. The page names the important cases.

## How to check it

One needs [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and Python. The comparator needs Linux and [bubblewrap](https://github.com/containers/bubblewrap), with the right to create user namespaces.

```bash
git clone https://github.com/amelieloher/euclidean-field-theories
cd euclidean-field-theories/sigma-model/lean
lake exe cache get                   # Mathlib, already compiled
lake build SigmaModel Comparator     # the library and the comparators
cd ../..
python3 scripts/check-sources.py sigma-model
python3 scripts/check-axioms.py sigma-model
scripts/verify-comparator.sh sigma-model
```

This is the largest library of the repository, with 12,600 files. The first script searches its sources for unproved statements, new axioms and options which weaken Lean. Only the open proofs of the challenge files are allowed. The second asks Lean for the axioms behind the main theorems. Only the three standard ones may occur: `propext`, `Classical.choice` and `Quot.sound`. The third runs the comparator, and it checks the proofs once more with Lean's kernel and with two independent kernels, NanoDa and con-ron. The [workflow](../../.github/workflows/sigma-model.yml) of this folder does the same on GitHub.

What no program can check is whether the formal statements say what the papers say. For this one has to read them.

## How it is organized

| Folder | Contents |
|---|---|
| [`SigmaModel/Defs`](SigmaModel/Defs) | the model, the observations, forms, the operator, the dynamics |
| [`SigmaModel/Statements`](SigmaModel/Statements) | the statements. [`Main.lean`](SigmaModel/Statements/Main.lean) and [`Main2.lean`](SigmaModel/Statements/Main2.lean) have the main theorems of the two papers. A statement is a definition with the name `X.Stmt` |
| [`SigmaModel/Proofs`](SigmaModel/Proofs) | the proofs. The proof of `X.Stmt` is called `X.proof` |
| [`SigmaModel/Statements/Bg`](SigmaModel/Statements/Bg), [`SigmaModel/Proofs/Bg`](SigmaModel/Proofs/Bg) | the background: harmonic analysis on the sphere, forms, Gaussian measures, polymer expansions, Markov processes |
| [`Comparator`](Comparator) | the two challenges and their solutions |

Numbers in the comments such as `L1025` are line numbers of the [LaTeX file of the first paper](../paper-stiffness/on-model-stiffness-mobility-mass.tex), and those with `P2:` belong to the [second](../paper-relaxation/on-model-relaxation-time.tex).

**Credits.** Parts of the background are adapted from the public libraries [balaban-lean](https://github.com/scottnarmstrong/balaban-lean), [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) and [RegularityStructures](https://github.com/scottnarmstrong/RegularityStructures) (Apache License 2.0), and from the libraries for the [φ⁴ model](../../phi44/lean/README.md) and for the [KPZ equation](../../kpz-2d/lean/README.md). The files name their sources.

The code in this folder is licensed under the [Apache License 2.0](LICENSE).
