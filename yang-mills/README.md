# Lattice Yang–Mills theory in dimension four

[![Build](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/yang-mills.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/yang-mills.yml)

[All five theories](../README.md) · [φ⁴ in dimension four](../phi44/README.md) · [long-range φ⁴](../phi44ep/README.md) · [O(n) model](../sigma-model/README.md) · **Yang–Mills** · [KPZ](../kpz-2d/README.md)

This folder contains the paper

> *The weak-coupling renormalization flow of four-dimensional lattice Yang–Mills theory* ([PDF](paper/weak-coupling-flow.pdf)),

a guide to its proof, and a [formalization in Lean](lean/README.md).

![A gauge field, averaged over growing lengths](figures/average.gif)

*A simulation of a gauge field with the group SU(2) on a lattice of side 24 in dimension four. Left: its energy density in a plane, relative to its mean, while the field is averaged over growing lengths. Right: the stiffness of the averaged field. It decreases with the length. The simulation averages with a heat flow, and the paper averages over blocks. The paper proves that the stiffness decreases at the rate which physicists computed, over an exponentially large range of lengths.*

## The problem

The forces between the quarks are described by a gauge theory with the group SU(3). Its coupling tends to zero at short distances, and it grows with the distance. This is called *asymptotic freedom*, and it was discovered by [Gross and Wilczek 1973](https://doi.org/10.1103/physrevlett.30.1343) and [Politzer 1973](https://doi.org/10.1103/physrevlett.30.1346). The computation is an expansion in the coupling, and it is trusted because it agrees with experiments and simulations.

[Wilson 1974](https://doi.org/10.1103/physrevd.10.2445) put the theory on a lattice. There it is an ordinary probability measure, and one can ask for a proof. One starts with a weak coupling at the lattice spacing and goes to larger and larger distances. Does the coupling grow, and at which rate? How far does one get before it is no longer small?

## The model

Fix $N\geq2$. A field $U$ puts a matrix $U_e$ of the group SU(N) on each link $e$ of a torus in dimension four. The product of the matrices around a small square $p$, a *plaquette*, is called $U(p)$; if a link is passed backwards, one takes the inverse matrix. Wilson's law is

$$d\mu(U)\propto\exp\Big(-\beta\sum_p\rho(U(p))\Big)\prod_edU_e ,\qquad\rho(V)=1-\frac1N\mathrm{Re}\ \mathrm{tr}V .$$

Here $dU_e$ is the uniform probability on the group. The number $\beta$ is large, and $1/\beta$ is the coupling at the lattice spacing. A field is *flat* if all plaquettes are equal to one. For large $\beta$ most plaquettes are close to one, and the field looks like $N^2-1$ copies of the electromagnetic field without charges.

Choose a group element $g(x)$ at each site $x$, and replace the matrix of each link from $x$ to $y$ by $g(x)U_eg(y)^{-1}$. The law does not change. This is *gauge invariance*.

Now average the field over blocks of side $b$, with a little noise, and repeat this. The field $U_m$ after $m$ steps describes the original field at the length $b^m$. We ask for its *stiffness* $\bar a_m$, the coefficient of its energy for slowly varying fields. At the start $\bar a_0=\beta$. The inverse of the stiffness is a measure for the coupling.

## What is proved

Put

$$\kappa=\frac{11N^2}{12\pi^2} ,\qquad R_e=\delta\beta^{-\frac{51}{121}}\exp\Big(\frac{12\pi^2}{11N^2}\beta\Big) ,$$

with a small number $\delta$ which depends only on $N$. All results hold for $N\geq2$ and large $\beta$, and the constants do not depend on $\beta$. Let $M$ be the largest number of steps with $b^M\leq R_e$. Theorems B to F are about tori whose side is a multiple of a fixed multiple of $b^M$.

- **Theorem A (correlation length).** In infinite volume the correlation length $\xi(\beta)$ is at least

$$c\beta^{-\frac{51}{121}}\exp\Big(\frac{12\pi^2}{11N^2}\beta\Big) .$$

  As far as we know, this is the first lower bound which grows with $\beta$, for a lattice gauge theory with a compact nonabelian Lie group in dimension four.

- **Theorem B (the flow of the stiffness).** For $m\lt M$ the stiffness decreases as

$$\bar a_{m+1}=\bar a_m-\kappa\log b-\frac{51}{121}\frac{\kappa^2\log b}{\bar a_m}+\text{error} ,$$

  where the sum of the errors over all steps is bounded. At the last length $b^M$ the stiffness is of order one.

- **Theorem C (the running coupling).** A coupling $g_m$ can also be read from the fluctuations of a single plaquette of the averaged field. Its inverse satisfies the equation of Theorem B, with $1/g_m$ in the place of $\bar a_m$ and an error of at most $Cg_m^2$ in each step. The coupling depends on $\beta$ and on the length $\ell$ only through the ratio $R_e/\ell$, up to a small error.

- **Theorems D and E (the operator).** In a fixed cube, and with high probability, the coefficients of the Helffer–Sjöstrand operator are close to $\bar a_m$ times those of the free field, if one transports them from link to link with the observed field. Theorem E looks at the least energy which is needed to move the mean of a plaquette. If one allows changes of the field only in a cube of radius $R$, then this energy is larger by a relative amount of the order $R^{-8}$, and not less, as long as $R$ is at most a small power of the stiffness.

- **Theorem F (local observables).** The covariances of smooth local gauge invariant functions of the averaged field, divided by $g_m^2$, have an expansion in powers of the running coupling to every order, uniformly in the length.

![The stiffness as a function of the length](figures/running.svg)

*Left: the stiffness in simulations of small systems with the group SU(2), for four values of* $\beta$ *(dots). It is read from the energy of a field which is averaged by a heat flow. The lines are solutions of the equation of Theorem B without its error, for a continuous length, starting at the fifth dot. Right: the same equation, step by step and over a long range, until the stiffness is about three. The marks on the axis show the length* $\beta^{-51/121}e^{\beta/\kappa}$.

## The argument, without rigor

**1. Average.** Write the field as $U=\exp(A)$. To leading order $A$ is a free field with the energy $\frac\beta2\sum_p\vert\mathrm{curl}A(p)\vert^2$. The energy of the averaged field is the least energy among the fine fields which can give this average, where the noise has an energy too, plus the contribution of the fluctuations.

**2. Four dimensions.** Take a slowly varying average. The best fine field is smaller by the factor $b$, and its curl is smaller by $b^2$. There are $b^4$ times as many points. So the quadratic energy does not change. Terms of higher order in the curl shrink at least by the factor $b^{-2}$. Only one number survives, the stiffness.

**3. The fluctuations.** For the group the fluctuations feel the field. A uniform field acts on them like a magnetic field on charged particles with a spin. The motion of the charge in the field raises the energy of the fluctuations. The spin lowers it, and this effect is twelve times as large. In numbers, $4-\frac13=\frac{11}3$. So fluctuations make the field less stiff, and the stiffness decreases by $\kappa\log b$ in each step.

**4. The next order** gives the second term in Theorem B. Now solve the equation. The stiffness is of order one when

$$m\log b=\frac\beta\kappa-\frac{51}{121}\log\beta+O(1) .$$

This is the length $R_e$. The first coefficient gives the exponential, and the second gives the power of $\beta$.

**5. Correlations.** At the length $R_e$ the averaged field is still nearly free. Two of its plaquettes which are a few blocks apart are clearly correlated. For a given original field they use independent noise. So their conditional means, which are functions of the original field in two distant places, have the same covariance, and the original field has correlations at the distance $R_e$.

![Energy levels](figures/landau.svg)

*Step 3. Left: the lowest energy levels of the fluctuations in a uniform field. For a spin along the field one level is negative. Right: the effect of the field on the fluctuations, to second order. This is the computation in the continuum. The paper proves it for the averages over blocks.*

## The operator, with coarse-graining

The quantity which the paper follows is a matrix, the second derivative $\mathrm{Hess}H_m(U)$ of the energy of the averaged field $U_m$. These are the coefficients of an operator.

Let $\mathsf X$ be a *vector field* on the space of all gauge fields: it gives an infinitesimal change of every link, depending on the whole field. The **Helffer–Sjöstrand operator** acts on vector fields. It is

$$\mathcal H_m=\nabla^{\ast}\nabla+\frac{N^2}2+\mathrm{Hess}H_m .$$

The first term contains derivatives with respect to the links, and the adjoint is taken in the law of $U_m$. The number $\frac{N^2}2$ is the Ricci curvature of the group, for the inner product $-\frac1N\mathrm{Re}\ \mathrm{tr}(XY)$. The last term is a matrix which joins the links of the lattice. For Wilson's law and at the field $U=1$ it is $\beta\mathrm{curl}^{\ast}\mathrm{curl}$. After several averages, and for slowly varying changes of the field $U=1$, it is close to $\bar a_m\mathrm{curl}^{\ast}\mathrm{curl}$. For other fields it depends on the field. So this is an elliptic operator with random coefficients, and the gauge field is the random medium. Covariances are given by its inverse.

The central fact is an exact formula for the coefficients at the next length. Let $V$ be the averaged field, and let $B$ be a small change of $V$. Then

$$\mathrm{Hess}H_{m+1}(V)(B,B)=\text{a mean}+\min_{\mathsf X}\Big\lbrace\langle\mathsf X,\mathcal H_V\mathsf X\rangle+\text{a linear term in }\mathsf X\Big\rbrace ,$$

where $\mathcal H_V$ is the operator of the law of the fine field, given the average $V$. The minimum runs over all vector fields of the fine field with finite energy. So the new coefficients are a **least energy of the old operator**.

| Homogenization | Lattice gauge theory |
|---|---|
| a random medium | the gauge field |
| the coefficients | the matrix $\mathrm{Hess}H_m(U)$ |
| a cube | a block, whose average $V$ is observed |
| a function with slope $p$ on the boundary | a change $B$ of the observed field |
| the energy of the cube | the least energy in the formula above |
| the corrector | the best change of the fine field |
| the error of a cube of radius $R$ | $R^{-8}$, from both sides, for $R$ up to a small power of the stiffness (Theorem E) |

![One exact step for one link](figures/step.svg)

*The formula for a single link with the group SU(2) and a noisy observation. The new coefficient is the sum of a mean and of a least energy, and the least energy is negative. The sum is positive near the flat field. Far away it is negative, and this is one reason why the field must be controlled in rough places.*

There are also differences, and they are important for the reader. The formula is exact at every step, and it needs no assumption. But its evaluation does not use a theorem of homogenization. The coefficients do not become deterministic by averaging over a large cube. They do so because the coupling is weak: near a flat field the operator is close to that of the free field. The paper solves the equation for the free field explicitly and bounds the error. So the coarse-graining of the operator gives the structure of the proof, and perturbation theory with rigorous errors gives the numbers.

## Why this is not a proof

- **Rough places.** The torus is exponentially large. Somewhere in it the field can be far from flat, and there no expansion is possible.
- **Many steps.** There are about $\beta$ steps. An error of the size $1/\bar a_m$ in each step would already change the power of $\beta$ in the result.
- **New terms.** Each step creates new terms in the energy. They must shrink faster than they are created, and the constants must be the same at all lengths.
- **The coefficients.** One cannot quote them. They must be computed for this average over blocks on the lattice.

## How it becomes a proof

| Step | In the argument | In the proof |
|---|---|---|
| [1. Observe the field](story/1-blocks.md) | average over blocks | a gauge covariant average with noise, from OpenAI's construction |
| [2. The exact step](story/2-exact-step.md) | the least energy, plus fluctuations | a formula for the new coefficients |
| [3. What shrinks](story/3-what-shrinks.md) | the best fine field is small and smooth | the free field, and its limit |
| [4. The two coefficients](story/4-coefficients.md) | charge and spin | determinants in a uniform field, and one integral over a shell |
| [5. Rough places](story/5-rough-places.md) | the field is nearly flat | reflection positivity |
| [6. All steps at once](story/6-all-steps.md) | errors do not matter | an induction on the accuracy, and not on the length |
| [7. The correlation length](story/7-correlation-length.md) | the averaged field has correlations | conditional expectations and the transfer operator |
| [8. The operator in a cube](story/8-cube.md) | | matching bounds for the error of a finite cube |

![The structure of the proof](figures/proof-map.svg)

*Orange: steps in which the Helffer–Sjöstrand operator is used. Blue: the results.*

## What was known

**Physics.** The first coefficient is due to [Gross and Wilczek 1973](https://doi.org/10.1103/physrevlett.30.1343) and [Politzer 1973](https://doi.org/10.1103/physrevlett.30.1346), the second to [Caswell 1974](https://doi.org/10.1103/physrevlett.33.244) and [Jones 1974](https://doi.org/10.1016/0550-3213(74)90093-5). [Hasenfratz and Hasenfratz 1980](https://doi.org/10.1016/0370-2693(80)90118-5) compared the coupling on the lattice with that in the continuum, and [Lüscher and Weisz 1995](https://doi.org/10.1016/0370-2693(95)00250-o) did this to the next order. [Creutz 1980](https://doi.org/10.1103/physrevd.21.2308) simulated the theory with the group SU(2) from strong to weak coupling, and [Lüscher, Weisz and Wolff 1991](https://doi.org/10.1016/0550-3213(91)90298-c) proposed a way to follow a coupling over many lengths, which [Lüscher, Sommer, Weisz and Wolff 1994](https://doi.org/10.1016/0550-3213(94)90629-7) used for the group SU(3).

**Mathematics.** Balaban proved the stability of the theory at short distances in finite volume, in a series of papers which ends with [Balaban 1989](https://doi.org/10.1007/bf01238433). [Magnen, Rivasseau and Sénéor 1993](https://doi.org/10.1007/bf02097397) constructed the theory for SU(2) with a fixed cutoff at large distances. These works follow the coupling toward short distances. Here one follows it toward large distances. [Chatterjee 2016](https://doi.org/10.1016/j.jfa.2016.04.032) found the leading term of the free energy for the group U(N).

**The averages over blocks.** They come from the recent [construction of OpenAI](https://github.com/yang-mills-group/OpenAI-YM-20261028), which is written in Lean. An account in words is [here](https://github.com/scottnarmstrong/yang-mills-informalization).

**The operator.** [Helffer and Sjöstrand 1994](https://doi.org/10.1007/BF02186817) and [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) used it for convex energies. Here the energy is not convex. The coarse-graining follows [Armstrong and Kuusi 2025](https://doi.org/10.1007/s00222-025-01370-9) and [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z).

## What is not proved

- There is no upper bound for the correlation length. Such a bound would prove the *mass gap*, that is, exponential decay of correlations.
- Nothing is said about distances much larger than $R_e$, where one expects that the coupling is no longer small.
- There is no statement about a limit in the continuum.
- The constants are not explicit. No statement applies to a given value of $\beta$, for example to those used in simulations.
- The infinite volume in Theorem A is a limit of tori whose sides are multiples of a number which depends on $\beta$. Every such limit satisfies the bound.

## The formalization

The theorems of the paper are proved in Lean 4. The library has about 700,000 lines, and it has two parts. The first part proves the main theorems for every average over blocks which has two properties, stated in Section 2 of the paper. It uses only [Mathlib](https://github.com/leanprover-community/mathlib4). The second part, the *bridge*, proves that the averages of OpenAI's construction have these properties. It uses the [Lean code of that construction](https://github.com/yang-mills-group/OpenAI-YM-20261028). Together they prove Theorem A without any assumption. The library contains no unproved statement, and only the three standard axioms of Lean are used. One example in the paper is not formalized; see the [differences from the paper](lean/docs/differences.md).

The theorems are stated once more in files which use nothing but Mathlib. If you want to read only one file, read [the statement of Theorem A](comparator/Comparator/TheoremA/Challenge.lean). Theorems A to F and two corollaries are in [this file](comparator/Comparator/Main/Challenge.lean). In these files the proofs are left open on purpose. A separate program checks that the library proves exactly these statements. See the page [**Lean formalization**](lean/README.md).

## What is in this folder

| | |
|---|---|
| [`paper/`](paper) | the paper, as [PDF](paper/weak-coupling-flow.pdf) and LaTeX, and the [program](paper/two-loop-table.py) which computes one table |
| [`story/`](story) | the steps of the proof |
| [`lean/`](lean) | the formalization of the paper |
| [`bridge/`](bridge) | the formalization of the two properties of the averages |
| [`comparator/`](comparator) | the statements of the theorems for the comparison |
| [`figures/`](figures) | the figures, and the programs which draw them |

For the use of AI and the license see the [front page](../README.md#use-of-ai).
