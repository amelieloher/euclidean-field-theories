# The long-range φ⁴ model: the Lean library

[Guide to the theory](../README.md) · [Correspondence with the paper](docs/correspondence.md) · [Differences from the paper](docs/differences.md)

This folder contains proofs in Lean 4 of the 150 numbered results of the [paper](../paper/phi44eps.pdf), and of what they use. One sentence of a lemma in the appendix is left out; see below. The only dependency is [Mathlib](https://github.com/leanprover-community/mathlib4). The library has about 370,000 lines.

## What is proved, and where to read it

One can read the main theorems without reading the library. Two *challenge files* state them. These files use only Mathlib, and they contain every definition which is needed.

| Theorem | Statement | Proof in the library |
|---|---|---|
| A: the running coupling | [`Static/Challenge.lean`](Comparator/Static/Challenge.lean), `TheoremA` | [`criticalPoint`](Phi44Eps/Proofs/Main/TheoremA/Main.lean) |
| B: two-point function | same file, `TheoremB` | [`criticalTwoPoint`](Phi44Eps/Proofs/Main/TheoremB/Main.lean) |
| C: the fixed point | same file, `TheoremC` | [`fixedPoint`](Phi44Eps/Proofs/Main/TheoremC/Main.lean) |
| D: the scaling limit | same file, `TheoremD` | [`scalingLimit`](Phi44Eps/Proofs/Main/TheoremD/Main.lean) |
| E: critical exponents | same file, `TheoremE` | [`criticalExponents`](Phi44Eps/Proofs/Main/TheoremE/Main.lean) |
| F: the critical dynamics exists | [`Dynamics/Challenge.lean`](Comparator/Dynamics/Challenge.lean), `TheoremF` | [`criticalDynamics`](Phi44Eps/Proofs/Main/TheoremF/Main.lean) |
| G: the dynamic exponent exists | same file, `TheoremG` | [`dynamicExponentExists`](Phi44Eps/Proofs/Main/TheoremG/Main.lean) |
| H: its value to second order | same file, `TheoremH` | [`dynamicExponentValue`](Phi44Eps/Proofs/Main/TheoremH/Main.lean) |
| A.1: heat-bath dynamics of Ising spins | same file, `TheoremA1` | [`heatBathExponents`](Phi44Eps/Proofs/Main/TheoremA1/Main.lean) |

A challenge file ends with one theorem, called `main`, whose proof is left open on purpose. The file `Solution.lean` next to it proves the same theorem from the library. The *comparator*, a program which belongs to Lean, checks that the two theorems are the same.

All other results of the paper are in the [table of correspondence](docs/correspondence.md).

## Differences from the paper

The statements in Lean are those of the paper, or stronger, with one small exception in the appendix. Four points are important if one compares them.

- The Ising model is the case $g=\infty$. The coupling is a number in $(0,\infty\rbrack$.
- That the critical point and the limits exist is part of what the theorems say. It is never an assumption.
- The scaling limit, the exponents and the other universal objects are defined as limits for the coupling $g=1$. The theorems say that for every other coupling the limits are the same.
- In the appendix, the critical heat-bath dynamics is described by the limits of its responses on tori, as in the definition before Theorem A.1. Lemma A.2 of the paper also says that these are the responses of a process on $\mathbb Z^3$. This sentence is not formalized, and nothing uses it.

The page on [differences](docs/differences.md) has the complete list for the main theorems. It also says where Lean proves a result by another argument than the paper.

## How to check it

One needs [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and Python. The comparator needs Linux and [bubblewrap](https://github.com/containers/bubblewrap), with the right to create user namespaces.

```bash
git clone https://github.com/amelieloher/euclidean-field-theories
cd euclidean-field-theories/phi44ep/lean
lake exe cache get                 # Mathlib, already compiled
lake build Phi44Eps Comparator     # the library and the comparators
cd ../..
python3 scripts/check-sources.py phi44ep
python3 scripts/check-axioms.py phi44ep
scripts/verify-comparator.sh phi44ep
```

The first script searches the sources of the library for unproved statements, new axioms and options which weaken Lean. Only the open proofs of the challenge files are allowed. The second asks Lean for the axioms behind the main theorems. Only the three standard ones may occur: `propext`, `Classical.choice` and `Quot.sound`. The third runs the comparator, and it checks the proofs once more with Lean's kernel and with two independent kernels, NanoDa and con-ron. The [workflow](../../.github/workflows/phi44ep.yml) of this folder does the same on GitHub.

What no program can check is whether the formal statements say what the paper says. For this one has to read them.

## How it is organized

| Folder | Contents |
|---|---|
| [`Phi44Eps/Defs`](Phi44Eps/Defs) | the model, the observations, the responses, the dynamics |
| [`Phi44Eps/Statements`](Phi44Eps/Statements) | the statements, by sections of the paper. A statement is a definition with the name `X.Stmt`, and its comment quotes the paper |
| [`Phi44Eps/Proofs`](Phi44Eps/Proofs) | the proofs, in the same order |
| [`Phi44Eps/Proofs/Main`](Phi44Eps/Proofs/Main) | the main theorems |
| [`Phi44Eps/Proofs/Foundations`](Phi44Eps/Proofs/Foundations) | results which the paper takes from the literature |
| [`Comparator`](Comparator) | the two challenges and their solutions |

Numbers in the comments which refer to lines of the paper are line numbers of [`phi44eps.tex`](../paper/phi44eps.tex).

**The background.** About a sixth of the library proves theorems which the paper cites and which are not in Mathlib. Among them are correlation inequalities (Griffiths, Ginibre, Griffiths–Hurst–Sherman, Fortuin–Kasteleyn–Ginibre, Lebowitz, and an inequality of Ding, Song and Sun), the theorems of Lee and Yang and of Newman on the zeros of the partition function, reflection positivity and the infrared bound, the covariance formula of Helffer and Sjöstrand, and the theory of reversible diffusions which the dynamics needs.

**Credits.** Some of the background is adapted from the [library for dimension four](../../phi44/lean/README.md) and from the [library for the KPZ equation](../../kpz-2d/lean/README.md).

The code in this folder is licensed under the [Apache License 2.0](LICENSE).
