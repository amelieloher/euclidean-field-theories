# The four-dimensional φ⁴ model: the Lean library

[Guide to the theory](../README.md) · [Correspondence with the paper](docs/correspondence.md) · [Differences from the paper](docs/differences.md)

This folder contains proofs in Lean 4 of all 85 numbered results of the [paper](../paper/phi44.pdf), with everything they use. The only dependency is [Mathlib](https://github.com/leanprover-community/mathlib4). The library has about 480,000 lines.

## What is proved, and where to read it

One can read the main theorems without reading the library. Two *challenge files* state them. These files use only Mathlib, and they contain every definition which is needed.

| Theorem | Statement | Proof in the library |
|---|---|---|
| A: critical point and two-point function | [`Static/Challenge.lean`](Comparator/Static/Challenge.lean), `TheoremA` | [`criticalTwoPoint`](Phi44/Proofs/Closed/ProofsCriticalTwoPoint.lean) |
| Proposition 1.1: susceptibility | same file, `Proposition11` | [`susceptibilityAsymptotics`](Phi44/Proofs/Closed/ProofsSusceptibilityAsymptotics.lean) |
| B: the coupling at a scale | same file, `TheoremB` | [`blockCouplingFlow`](Phi44/Proofs/Closed/ProofsBlockCouplingFlow.lean) |
| C: coupling with a free field | same file, `TheoremC` | [`gaussianCouplingBound`](Phi44/Proofs/Closed/ProofsGaussianCouplingBound.lean) |
| Corollary 1.2: distance to the free field | same file, `Corollary12` | [`wassersteinFreeField`](Phi44/Proofs/Closed/ProofsWassersteinFreeField.lean) |
| D: dynamics | [`Dynamics/Challenge.lean`](Comparator/Dynamics/Challenge.lean), `TheoremD` | [`equilibriumDynamics`](Phi44/Proofs/Closed/ProofsEquilibriumDynamics.lean) |
| Proposition 1.3: stiffness and mobility at a finite length | same file, `Proposition13` | [`finiteLengthStiffnessMobility`](Phi44/Proofs/Closed/ProofsFiniteLengthStiffnessMobility.lean) |
| E: nearly Gaussian integration by parts | same file, `TheoremE` | [`approxGaussianIBP`](Phi44/Proofs/Closed/ProofsApproxGaussianIBP.lean) |

A challenge file ends with one theorem, called `main`, whose proof is left open on purpose. The file `Solution.lean` next to it proves the same theorem from the library. The *comparator*, a program which belongs to Lean, checks that the two theorems are the same.

All other results of the paper are in the [table of correspondence](docs/correspondence.md).

## Differences from the paper

The statements in Lean are those of the paper, or stronger. Three points are important if one compares them.

- *For small* $g$ means that there is a number $g_0\gt0$ such that the statement holds for all $0\lt g\leq g_0$, or for all $0\lt g\lt g_0$. The constants are chosen before $g$, except where the paper writes $O_g$.
- The critical mass, the stiffness and the mobility are *defined*: as an infimum, as a limit, and as a least energy. The theorems then also say that these definitions make sense. Nothing is hidden in an assumption.
- In Theorem E, the mobility is a least energy by definition. So the best constant in this theorem is almost a definition in Lean. That this number is the mobility of the dynamics is part of Theorem D.

The page on [differences](docs/differences.md) has the complete list for the main theorems. It also says where Lean proves a result by another argument than the paper.

## How to check it

One needs [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and Python. The comparator needs Linux and [bubblewrap](https://github.com/containers/bubblewrap), with the right to create user namespaces.

```bash
git clone https://github.com/amelieloher/euclidean-field-theories
cd euclidean-field-theories/phi44/lean
lake exe cache get              # Mathlib, already compiled
lake build Phi44 Comparator     # the library and the comparators
cd ../..
python3 scripts/check-sources.py phi44
python3 scripts/check-axioms.py phi44
scripts/verify-comparator.sh phi44
```

The first script searches the sources of the library for unproved statements, new axioms and options which weaken Lean. Only the open proofs of the challenge files are allowed. The second asks Lean for the axioms behind the main theorems. Only the three standard ones may occur: `propext`, `Classical.choice` and `Quot.sound`. The third runs the comparator, and it checks the proofs once more with Lean's kernel and with two independent kernels, NanoDa and con-ron. The [workflow](../../.github/workflows/phi44.yml) of this folder does the same on GitHub.

What no program can check is whether the formal statements say what the paper says. For this one has to read them.

## How it is organized

| Folder | Contents |
|---|---|
| [`Phi44/Defs`](Phi44/Defs) | the model, the observations, the operator, the dynamics |
| [`Phi44/Statements`](Phi44/Statements) | the statements, by sections of the paper. A statement is a definition with the name `X.Stmt`, and its comment quotes the paper |
| [`Phi44/Proofs`](Phi44/Proofs) | the proofs, in the same order |
| [`Phi44/Proofs/Closed`](Phi44/Proofs/Closed) | the final theorems, in which nothing is left to assume |
| [`Phi44/Proofs/Foundations`](Phi44/Proofs/Foundations) | results which the paper takes from the literature |
| [`Comparator`](Comparator) | the two challenges and their solutions |

Numbers such as `L1025` in the comments are line numbers of [`phi44.tex`](../paper/phi44.tex).

**The background.** About a tenth of the library proves theorems which the paper cites and which are not in Mathlib. The largest is the criterion of Gunaratnam, Panagiotis, Panis and Severo for the uniqueness of the critical Gibbs measure, with the correlation inequalities and the random currents behind it. Others are the infrared bound, the covariance formula of Helffer and Sjöstrand, the inequality of Brascamp and Lieb, the asymptotics of the lattice Green function, and the existence, uniqueness and reversibility of the Langevin dynamics.

**Credits.** The construction of Brownian motion is adapted from [elboim-sly](https://github.com/scottnarmstrong/elboim-sly) (Apache License 2.0).

The code in this folder is licensed under the [Apache License 2.0](LICENSE).
