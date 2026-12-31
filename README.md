# Euclidean field theories

[![φ⁴ in dimension four](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44.yml)
[![Long-range φ⁴](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44ep.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44ep.yml)
[![O(n) model](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/sigma-model.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/sigma-model.yml)
[![Yang–Mills](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/yang-mills.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/yang-mills.yml)
[![KPZ](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/kpz-2d.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/kpz-2d.yml)

**Authors of this repository: Scott Armstrong and Amélie Loher**

This repository contains eight papers about five random fields, a guide to each of the five, and proofs of the theorems in Lean. The fields come from different parts of physics: magnets, the forces between quarks, growing interfaces. The papers ask the same question about all of them, and they share one idea. This page explains the question and the idea, and it leads to the five guides.

![A random field, observed at larger and larger lengths](figures/observe.gif)

*Left: a plane through a Gaussian field in dimension four. It is averaged over blocks of side three and rescaled, a little noise is added, and then this is repeated. Every picture is again a random field. Right: if the field has an interaction, then so has every observed field. The points show its strength at each length for the φ⁴ model, to leading order.*

## The question

Put a number at each site of a lattice, or a vector, or a matrix on each link, and let neighbors interact. This gives a probability measure on fields. The interaction is simple at the length of the lattice. What does the field look like from far away?

In four of our five theories the dimension is chosen such that rescaling does not change the strength of the interaction, and in the fifth one it changes it very slowly. So one has to look at the fluctuations. They change the strength by a small amount at each length. There are many lengths, and the small amounts add up. In physics one says that the *coupling runs*.

![The coupling as a function of the length](figures/flows.svg)

*The strength of the interaction at the length* $R$ *in the five theories, schematically. It disappears, or it settles at a small number, or it grows until it is no longer small. The band for the KPZ equation stands for an upper and a lower bound.*

Physicists found these curves with the renormalization group, by expansions in the coupling, as long as it is small. The papers prove them there, and the errors do not accumulate. For the KPZ equation they also give bounds beyond this range. From the curves they compute what one can observe: correlations, critical exponents, correlation lengths, relaxation times, the size of fluctuations.

## The five guides

<table>
<tr>
<td width="210"><a href="phi44/README.md"><img src="figures/thumbs/phi44.png" width="190" alt="The coefficient of the operator"></a></td>
<td>

[**The φ⁴ model in dimension four**](phi44/README.md)

A model of a magnet at its critical point. The interaction disappears like the inverse of the logarithm of the length. We compute the traces which it leaves. The two-point function is that of a free field times $1+\frac1{54\log\vert x\vert}$, up to smaller terms, and the dynamics is a little slower than that of a free field.

</td>
</tr>
<tr>
<td width="210"><a href="phi44ep/README.md"><img src="figures/thumbs/phi44ep.png" width="190" alt="A critical field, observed from far away"></a></td>
<td>

[**The long-range φ⁴ model just below its critical dimension**](phi44ep/README.md)

Here the interaction does not disappear. From every positive starting value, however large, it moves to the same small number. So all these models, and the Ising model, have the same scaling limit, which is not Gaussian. We compute critical exponents, also that of the dynamics.

</td>
</tr>
<tr>
<td width="210"><a href="sigma-model/README.md"><img src="figures/thumbs/sigma-model.png" width="190" alt="Averages of spins"></a></td>
<td>

[**The O(n) model in dimension two**](sigma-model/README.md)

Unit vectors with three or more components on a square lattice at low temperature. Neighbors are nearly parallel, but the order is lost at a length which is exponentially large in the inverse temperature. We follow the stiffness of the field up to this length, and we find the time in which the model forgets its past.

</td>
</tr>
<tr>
<td width="210"><a href="yang-mills/README.md"><img src="figures/thumbs/yang-mills.png" width="190" alt="An averaged gauge field"></a></td>
<td>

[**Yang–Mills theory on a lattice in dimension four**](yang-mills/README.md)

The theory of the forces between quarks, without the quarks. The coupling grows with the length, as predicted by asymptotic freedom. We follow it until it is of order one, and this gives a lower bound for the correlation length. The averages over blocks, and a first rough bound for each step, are taken from the recent [construction of OpenAI](https://github.com/yang-mills-group/OpenAI-YM-20261028).

</td>
</tr>
<tr>
<td width="210"><a href="kpz-2d/README.md"><img src="figures/thumbs/kpz-2d.png" width="190" alt="A growing interface"></a></td>
<td>

[**The KPZ equation in dimension two**](kpz-2d/README.md)

An interface which grows at random. The coupling increases with the length, and again there is an exponentially large length at which it is no longer small. We follow it up to this length and beyond. At larger lengths the noise and the diffusivity both grow without bound, but the coupling stays of order one. The interface is rougher than a Gaussian field.

</td>
</tr>
</table>

All guides are built in the same way. They describe the problem and the results, then the argument without rigor and the role of the operator, and then what is missing for a proof and how the paper supplies it. Each step has its own page. A good place to begin is the [first one](phi44/README.md): it is the simplest case in which the whole argument is needed.

## The idea

### The field is a random medium

Let $H(\varphi)$ be the energy of a field $\varphi$ on a finite lattice, so that its law $\mu$ has a density proportional to $e^{-H}$. Let $\partial$ be the gradient with respect to the values of the field at all sites, and $\partial^{\ast}$ its adjoint with respect to $\mu$. The **Helffer–Sjöstrand operator** is

$$\mathcal H=\partial^{\ast}\partial+H''(\varphi) .$$

It acts on functions $u(\varphi,x)$ of the field and of a site. The Hessian $H''(\varphi)$ is a matrix which joins the sites. Covariances are given by the inverse of the operator,

$$\mathrm{cov}(F,G)=\mathbb E\big\lbrack\langle\partial F,\mathcal H^{-1}\partial G\rangle\big\rbrack ,$$

and if the field moves by the Langevin equation, then the correlations in time are given in the same way by the operators $e^{-t\mathcal H}$.

If the energy is quadratic, then $H''$ does not depend on the field. For the free field it is the lattice Laplacian $-\Delta$. For any other energy it depends on the field. Then this is an elliptic equation with random coefficients. The field is the medium, and the Hessian gives its coefficients. One can think of a particle which walks on the lattice in a potential, while the potential itself moves.

![A walk in a moving potential](phi44/figures/walk.gif)

*The operator of the φ⁴ model. Left: the potential in which the particle walks, a function of the field. Right: the weight of the particle at each site, started at one site. The colors show its square root, relative to the maximum in each picture.*

So questions about the field become questions of *homogenization*: what does such an equation look like at large lengths? [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) discovered this for fields with a uniformly convex energy. In their case the coefficients are between two positive constants, and at large lengths they converge. In the theories of this repository the coefficients can be negative, or they change at every length, or both.

### Coarse-graining the operator

In homogenization one does not pass to infinite length at once. One takes a cube, prescribes the average slope of a function in it, and lets the function find its least energy. This energy defines the effective coefficients of the cube. Then one goes to a larger cube, and so on. This is a renormalization group for the coefficients of an equation. If the medium is critical, then the coefficients keep changing over many lengths: they run. They may converge very slowly, or not at all. In this form it was used by [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z) for a Brownian particle in a random drift; see also the guides on [this problem](https://github.com/scottnarmstrong/SuperdiffusionCLT) and on [a diffusion in a weak random drift in the plane](https://github.com/scottnarmstrong/drift-problem-2d), where the drift is not incompressible.

There the medium is given. Here it is the field itself, whose law at large lengths is what one wants to know. What is a cube?

The answer is an **observation**. Take averages $T\varphi$ of the field over blocks of side $b$, suitably rescaled, and add independent standard Gaussian noise. The observed field $\varphi'$ lives on a coarser lattice. It has an energy $H_1$ of its own,

$$e^{-H_1(\varphi')}=\text{const}\int e^{-H(\varphi)-\frac12\vert T\varphi-\varphi'\vert^2}d\varphi .$$

This is a version of the block spin transformation of [Kadanoff 1966](https://doi.org/10.1103/PhysicsPhysiqueFizika.2.263) and [Wilson 1971](https://doi.org/10.1103/PhysRevB.4.3174), and one usually controls the integral by an expansion. We begin differently. Fix the observation $\varphi'$. The fine field still fluctuates, but its averages are nearly prescribed, as the slope in a cube. Now ask how the energy changes if the observation is moved in the direction $h$. Differentiate twice:

$$\langle h,H_1''(\varphi')h\rangle=\vert h\vert^2-\mathrm{var}\big(\langle h,T\varphi\rangle\ \big\vert\ \varphi'\big) .$$

The law of $\varphi$, given the observation, has a Helffer–Sjöstrand operator too, and its Hessian is $H''+T^{\ast}T$. The variance is an energy of this operator. If one inserts this and completes the square, one gets a minimum over all functions $u(\varphi,x)$ of the fine field:

$$\langle h,H_1''(\varphi')h\rangle=\min_u\mathbb E\big\lbrack\vert\partial u\vert^2+\langle u,H''(\varphi)u\rangle+\vert Tu-h\vert^2\ \big\vert\ \varphi'\big\rbrack .$$

This identity is exact. **The coefficients at the next length are a least energy of the operator at this length.** It is the formula for the cube, with the observed average $h$ in the place of the slope. And the observed field is again a field with an energy, so one can repeat it.

![One step of the renormalization group](figures/loop.svg)

| Homogenization | A random field |
|---|---|
| a random medium | the field |
| the coefficients | the Hessian $H''(\varphi)$ of the energy |
| a cube of side $\ell$ | an observation at the length $\ell$ |
| the average over the medium in the cube | the conditional expectation, given the observation |
| the average slope in the cube | the change $h$ of the observed field |
| the corrector | the minimizer $u$, the response of the fine field |
| larger cubes | repeated observations |
| the coefficients converge | the coefficients run |

A minimum is useful in two ways. Every trial function $u$ gives an upper bound for the new coefficients, and the dual problem gives lower bounds. In the φ⁴ model they hold for every field, and not only for typical ones. So they can be repeated through all lengths. The numbers in the flow come from the leading order, where the field is nearly Gaussian and the minimizer is nearly explicit.

### How the five theories use it

The idea does not take the same form everywhere, and it is not the only tool. The guides say where it enters and where it does not.

| | What plays the role of the coefficients | What the operator does |
|---|---|---|
| [φ⁴ in dimension four](phi44/README.md#the-operator) | the Hessian, and then the operator itself | It organizes the whole proof. The first coarse-graining gives the coupling and the stiffness, the second gives the mobility and the dynamics. |
| [long-range φ⁴](phi44ep/README.md#where-the-operator-enters) | the mobility at a length, given the field at larger lengths | It gives the dynamics. The theorems about the measure use correlation inequalities, since the coupling can be infinite. |
| [O(n) model](sigma-model/README.md#the-operator-with-coarse-graining) | the energy which is needed to rotate a square of spins | It gives the mobility and the dynamics. The stiffness is found before, by an induction which follows the law of the spins, as in the work of [OpenAI](https://github.com/openai/math/tree/main/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026) on three and four components. |
| [Yang–Mills](yang-mills/README.md#the-operator-with-coarse-graining) | the Hessian, for vector fields on a group | The exact formula is the skeleton of the proof. The coefficients are computed near flat fields, by perturbation theory with rigorous errors. |
| [KPZ](kpz-2d/README.md#the-operator-with-coarse-graining) | the attraction between two particles in the same medium | It gives the flow at weak coupling. At strong coupling the proofs are geometric and do not use it. |

## What is not done here

- Most theorems need a small coupling, and the papers do not say how small. The long-range model allows every coupling, but there the model has to be close to its critical dimension. For the KPZ equation some theorems hold without a small coupling.
- The correlation length and the relaxation time in the O(n) model are found up to a constant. For Yang–Mills there is only a lower bound. Beyond the length at which the coupling is of order one the paper says nothing, and in particular it does not prove a mass gap.
- With two exceptions, the papers do not construct an interacting field in the continuum. The exceptions are the scaling limit of the long-range models and a stationary measure of the critical stochastic heat flow, which we do not know to be unique. For the KPZ equation at strong coupling there are only limits along subsequences.

## What was known

What was known about each theory is described in its guide. Here are the sources of the common idea.

**The renormalization group.** It has its origin in quantum field theory. The form for critical phenomena, with averages over blocks, is due to [Kadanoff 1966](https://doi.org/10.1103/PhysicsPhysiqueFizika.2.263) and Wilson; see the review of [Wilson and Kogut 1974](https://doi.org/10.1016/0370-1573(74)90023-4). In mathematics, block spin transformations with rigorous bounds were developed by [Gawędzki and Kupiainen 1985](https://doi.org/10.1007/BF01212281) and by many others. The book of [Bauerschmidt, Brydges and Slade 2019](https://doi.org/10.1007/978-981-32-9593-3) is an introduction to another rigorous method, which decomposes the covariance of the field instead of taking averages over blocks.

**The operator.** [Helffer and Sjöstrand 1994](https://doi.org/10.1007/BF02186817) used it for the correlations of Gibbs measures. It is a form of the Laplacian of Witten. [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) homogenized it, and [Giacomin, Olla and Spohn 2001](https://doi.org/10.1214/aop/1015345600) did this for the dynamics. Quantitative results are due to [Armstrong and Wu 2022](https://doi.org/10.1002/cpa.22031), [Dario and Wu](https://arxiv.org/abs/2002.02946) and [Armstrong and Dario 2024](https://doi.org/10.1214/23-EJP1072). [Bauerschmidt and Bodineau 2020](https://doi.org/10.1007/s00220-019-03553-x) used it scale by scale for hierarchical models.

**Coarse-graining.** The energy of a cube with a given slope goes back to [Dal Maso and Modica 1986](https://doi.org/10.1515/crll.1986.368.28). [Armstrong and Smart 2016](https://doi.org/10.24033/asens.2287) added a dual energy and made the method quantitative; see the book of [Armstrong, Kuusi and Mourrat 2019](https://doi.org/10.1007/978-3-030-15545-2). [Armstrong and Kuusi 2025](https://doi.org/10.1007/s00222-025-01370-9) turned this into a renormalization group which works when the coefficients are very large or very small, and [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z) followed running coefficients with it.

## The papers

| Theory | Paper | Authors |
|---|---|---|
| φ⁴ in dimension four | *The four-dimensional φ⁴ model at weak coupling* ([PDF](phi44/paper/phi44.pdf), 144 pages) | Scott Armstrong and Amélie Loher |
| long-range φ⁴ | *The long-range φ⁴ model just below its critical dimension* ([PDF](phi44ep/paper/phi44eps.pdf), 218 pages) | Scott Armstrong and Amélie Loher |
| O(n) model | *The two-dimensional O(n) model: running stiffness, mobility and mass* ([PDF](sigma-model/paper-stiffness/on-model-stiffness-mobility-mass.pdf), 186 pages) | |
| | *The relaxation time of the two-dimensional O(n) model* ([PDF](sigma-model/paper-relaxation/on-model-relaxation-time.pdf), 160 pages) | |
| Yang–Mills | *The weak-coupling renormalization flow of four-dimensional lattice Yang–Mills theory* ([PDF](yang-mills/paper/weak-coupling-flow.pdf), 194 pages) | |
| KPZ | *Weak coupling for the KPZ equation in two space dimensions* ([PDF](kpz-2d/paper-weak/KPZ-weak.pdf), 111 pages) | Scott Armstrong and Amélie Loher |
| | *Strong coupling for the KPZ equation in two space dimensions* ([PDF](kpz-2d/paper-strong/KPZ-strong.pdf), 162 pages) | |
| | *Weak and strong coupling for the critical two-dimensional stochastic heat flow* ([PDF](kpz-2d/paper-shf/KPZ-SHF.pdf), 53 pages) | |

The LaTeX files are next to the PDFs. Five of them are not signed by the human authors; see [Use of AI](#use-of-ai).

## The formalization

The main theorems of all eight papers are proved in Lean 4, with the propositions and lemmas behind them. No proof is missing, and only the three standard axioms of Lean are used. Some formal statements differ from the printed ones. A few auxiliary results are weaker or are left out. The formal theorems of the last paper are about every limit of the smoothed equation. That there is only one limit, the critical stochastic heat flow, is a [theorem of Tsai](https://arxiv.org/abs/2410.14657), which is not formalized; the few assertions which need it have it as a hypothesis. Each library has a page which lists these differences. Together the five libraries have about 3.8 million lines.

One does not have to read them to know what is proved. For each theory there are short files which use nothing but [Mathlib](https://github.com/leanprover-community/mathlib4) and which state the theorems with all definitions. A separate program, the *comparator*, checks that the library proves exactly these statements, and it checks the proofs once more with independent programs. For the final statements on Yang–Mills this needs more memory than the machines of GitHub have, so the workflow there checks only the statements which lead to them. The page of each library explains how to read the statements, how they differ from the printed ones, and how to run the checks.

| Library | Lines | Uses, besides Mathlib |
|---|---|---|
| [φ⁴ in dimension four](phi44/lean/README.md) | 480,000 | |
| [long-range φ⁴](phi44ep/lean/README.md) | 370,000 | |
| [O(n) model](sigma-model/lean/README.md) | 1,830,000 | [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) |
| [Yang–Mills](yang-mills/lean/README.md) | 730,000 | the [construction of OpenAI](https://github.com/yang-mills-group/OpenAI-YM-20261028) |
| [KPZ](kpz-2d/lean/README.md) | 430,000 | |

## Use of AI

Scott Armstrong and Amélie Loher began this project in April 2025. They sign the three papers on which they actively worked: φ⁴ in dimension four, long-range φ⁴, and KPZ at weak coupling. The ideas, in particular the coarse-graining of the Helffer–Sjöstrand operator, are theirs, and AI agents helped to work out the technical details. With GPT-6.3 Astra it then became possible to ask agents to treat the other theories in a similar way. Those five papers were written by AI agents and are not signed by the human authors.

All the Lean code was written by AI agents. The guides and their figures were made with Claude Opus 5.6.

## Citation and license

Please cite the papers, and this repository with [`CITATION.cff`](CITATION.cff). The file [`formalization.yaml`](formalization.yaml) describes the Lean libraries in the format of the Mathlib Initiative.

The Lean code and the scripts which check it are licensed under the Apache License 2.0. The papers, the guides, the figures and the programs which draw them are not; all rights to them are reserved. See [`LICENSE.md`](LICENSE.md). The folder [`figures`](figures/README.md) explains how the figures were made.
