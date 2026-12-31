# The two-dimensional KPZ equation: the Lean library

[Guide to the theory](../README.md) · [Differences from the papers](docs/differences.md) · Correspondence with the [first](docs/correspondence-weak.md), [second](docs/correspondence-strong.md) and [third](docs/correspondence-shf.md) paper

This folder contains proofs in Lean 4 of the numbered results of the three papers, on [weak coupling](../paper-weak/KPZ-weak.pdf), on [strong coupling](../paper-strong/KPZ-strong.pdf) and on the [critical stochastic heat flow](../paper-shf/KPZ-SHF.pdf), and of what they use. Some auxiliary results have a weaker form than in print; see below. The only dependency is [Mathlib](https://github.com/leanprover-community/mathlib4). The library has about 430,000 lines.

## What is proved, and where to read it

One can read the main theorems without reading the library. Five *challenge files* state them. These files use only Mathlib, and they contain every definition which is needed.

| Theorem | Statement | Proof in the library |
|---|---|---|
| **First paper** | [`Weak/Challenge.lean`](KPZChallenges/Weak/Challenge.lean) | |
| A: the flow of the coupling | `theoremA` | [`Weak.theoremA`](KPZ/Frozen/Weak/TheoremA.lean) |
| B: the coupling read from the dynamics | `theoremB` | [`Weak.theoremB`](KPZ/Frozen/Weak/TheoremB.lean) |
| **Second paper** | [`Strong/Challenge.lean`](KPZChallenges/Strong/Challenge.lean) | |
| A: growth of the fluctuations | `theoremA` | [`Strong.theoremA`](KPZ/Frozen/Strong/TheoremA.lean) |
| B: the coupling at large scales | `theoremB` | [`Strong.theoremB`](KPZ/Frozen/Strong/TheoremB.lean) |
| Corollary 1.3: the coupling at all scales | `allScales` | [`Strong.allScales`](KPZ/Frozen/Strong/AllScales.lean) |
| C: strong limits | `theoremC` | [`Strong.theoremC`](KPZ/Frozen/Strong/TheoremC.lean) |
| Corollary 5.22: the velocity | `negativeVelocity` | [`Strong.negativeVelocity`](KPZ/Frozen/Strong/NegativeVelocity.lean) |
| Corollary 7.3: all ends at once | `boxPlane` | [`Strong.boxPlane`](KPZ/Frozen/Strong/BoxPlane.lean) |
| **Third paper** | | |
| A: a stationary measure | [`SHF/Challenge.lean`](KPZChallenges/SHF/Challenge.lean), `theoremA`, `stationary_partRegularity` | [`theoremA`](KPZ/Frozen/SHF/TheoremA.lean), [regularity](KPZ/Frozen/SHF/TheoremARegularity.lean) |
| B: the coupling at every radius | same file, `theoremB` | [`theoremB`](KPZ/Frozen/SHF/TheoremB.lean) |
| C: fluctuations | [`SHFFluct/Challenge.lean`](KPZChallenges/SHFFluct/Challenge.lean), `theoremC`, `tsai_sizeFunction` | [`theoremC`](KPZ/Frozen/SHF/TheoremC.lean), [size](KPZ/Frozen/SHF/TheoremCSizeFunction.lean) |
| D: free energy | same file, `theoremD`, `theoremD_partExchange`, `tsai_exchange`, `tsai_mollifierIndependence` | [`theoremD`](KPZ/Frozen/SHF/TheoremD.lean), exchange of limits [along a sequence](KPZ/Frozen/SHF/TheoremDExchange.lean) and [in general](KPZ/Frozen/SHF/TheoremDExchangeTsai.lean), [mollifier](KPZ/Frozen/SHF/TheoremDMollifier.lean) |
| E: the polymer | [`SHFPolymer/Challenge.lean`](KPZChallenges/SHFPolymer/Challenge.lean), `theoremE_partLimit`, `theoremE` | [part (a)](KPZ/Frozen/SHF/TheoremELimit.lean), [parts (b) to (d)](KPZ/Frozen/SHF/TheoremE.lean) |
| F: limits at large times | same file, `theoremF` | [`theoremF`](KPZ/Frozen/SHF/TheoremF.lean) |

In a challenge file the proofs of these theorems are left open on purpose. The file `Solution.lean` next to it proves the same theorems from the library. The *comparator*, a program which belongs to Lean, checks that the theorems are the same.

## Differences from the papers

The most important difference concerns the third paper. The critical stochastic heat flow is unique, by a [theorem of Tsai](https://arxiv.org/abs/2410.14657). The library does not prove this theorem. It proves the results of the paper for *every* limit point of the mollified equation, and in general the constants are the same for all limit points. Five assertions need uniqueness, for instance that the free energy does not depend on the mollifier. They are proved from uniqueness as an explicit hypothesis, [`TsaiFacts`](KPZ/Statements/SHF/Tsai.lean). In the table above these are the theorems with names which begin with `tsai`.

The theorems of the first two papers have no additional hypothesis on the equation. They use a version of the white noise with regular paths, and the library proves that every white noise has one. The page on [differences](docs/differences.md) describes the other points. A few lemmas are weaker in Lean than in print, and no main theorem needs the stronger form.

## How to check it

One needs [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and Python. The comparator needs Linux and [bubblewrap](https://github.com/containers/bubblewrap), with the right to create user namespaces.

```bash
git clone https://github.com/amelieloher/euclidean-field-theories
cd euclidean-field-theories/kpz-2d/lean
lake exe cache get              # Mathlib, already compiled
lake build KPZ KPZChallenges    # the library and the comparators, about an hour on 8 cores
cd ../..
python3 scripts/check-sources.py kpz-2d
python3 scripts/check-axioms.py kpz-2d
scripts/verify-comparator.sh kpz-2d
```

The first script searches the sources of the library for unproved statements, new axioms and options which weaken Lean. Only the open proofs of the challenge files are allowed. The second asks Lean for the axioms behind the main theorems. Only the three standard ones may occur: `propext`, `Classical.choice` and `Quot.sound`. The third runs the comparator, and it checks the proofs once more with Lean's kernel and with two independent kernels, NanoDa and con-ron. The [workflow](../../.github/workflows/kpz-2d.yml) of this folder does the same on GitHub.

What no program can check is whether the formal statements say what the papers say. For this one has to read them.

## How it is organized

| Folder | Contents |
|---|---|
| [`KPZ/Frozen`](KPZ/Frozen) | the main theorems, one in each file |
| [`KPZ/Defs`](KPZ/Defs) | the noise, the equation, the measurements, the flow |
| [`KPZ/Statements`](KPZ/Statements) | the statements of the propositions and lemmas. A statement is a definition with the name `X.Stmt`, and its comment quotes the paper |
| [`KPZ/Proofs`](KPZ/Proofs) | the proofs |
| [`KPZ/Proofs/Foundations`](KPZ/Proofs/Foundations) | results which the papers take from the literature |
| [`KPZChallenges`](KPZChallenges) | the five challenges and their solutions |

The folders `Weak`, `Strong` and `SHF` belong to the three papers. The folders `Sec05` to `Sec11` contain results which the first two papers share, and their numbers are not section numbers of the papers. The tables of correspondence give the places.

**The background.** About a fifth of the proofs concerns facts which the papers take from the literature. Among them are space-time white noise, Brownian bridges, the Feynman–Kac formula, existence and uniqueness of the solution and of its stationary law, and Ehrhard's inequality.

**Credits.** The proof of Ehrhard's inequality and the theory of random measures are adapted from [Critical2DKPZ](https://github.com/scottnarmstrong/Critical2DKPZ). Some smaller files are adapted from [ASDExplicitGamma](https://github.com/scottnarmstrong/ASDExplicitGamma), [RegularityStructures](https://github.com/scottnarmstrong/RegularityStructures), [DOZZ](https://github.com/scottnarmstrong/DOZZ), [elboim-sly](https://github.com/scottnarmstrong/elboim-sly) and [FPP-variance](https://github.com/nitromannitol/FPP-variance). All of them have the Apache License 2.0, and the files name their sources.

The code in this folder is licensed under the [Apache License 2.0](LICENSE).
