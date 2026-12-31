# The two-dimensional $O(n)$ model at low temperature

[![Build](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/sigma-model.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/sigma-model.yml)

[All five theories](../README.md) · [φ⁴ in dimension four](../phi44/README.md) · [long-range φ⁴](../phi44ep/README.md) · **O(n) model** · [Yang–Mills](../yang-mills/README.md) · [KPZ](../kpz-2d/README.md)

This folder contains two papers

> *The two-dimensional O(n) model: running stiffness, mobility and mass* ([PDF](paper-stiffness/on-model-stiffness-mobility-mass.pdf)),
>
> *The relaxation time of the two-dimensional O(n) model* ([PDF](paper-relaxation/on-model-relaxation-time.pdf)),

a guide to their proofs, and a [formalization in Lean](lean/README.md).

![Averages of spins](figures/blocks.gif)

*A simulation of the model with three components on a torus of side 512. Each spin is a point on the unit sphere, and its color shows the direction. Then the spins are averaged over larger and larger squares. The averages are vectors in the unit ball. They become shorter, and their colors fade. At a distance which is exponentially large in the inverse temperature nothing is left of the order. The papers follow the model through all these lengths.*

## The problem

Put a unit vector at each site of a square lattice, and let neighboring vectors prefer to be parallel. At low temperature neighbors are nearly parallel. How far does the order reach?

If the vectors have two components, then at low temperature the correlations decay only like a power of the distance: there are bounds of this kind from above ([McBryan and Spencer 1977](https://doi.org/10.1007/BF01609854)) and from below ([Fröhlich and Spencer 1981](https://doi.org/10.1007/BF01208273)). [Polyakov 1975](https://doi.org/10.1016/0370-2693(75)90161-6) predicted that three components behave differently. The sphere is curved, and because of this the thermal fluctuations at each length make the order a little weaker. The *stiffness* of the model, which measures how hard it is to bend the field, decreases slowly with the length. After an exponentially large distance it is used up. In the other direction, toward short distances, the stiffness grows, and the spins look more and more like a free field. This is called *asymptotic freedom*, and it also happens in [Yang–Mills theory](../yang-mills/README.md) in dimension four.

The papers prove this picture for every number $n\geq3$ of components. And they ask the same question for the time: how fast does a large region of spins turn, and how long does the model remember its past?

## The model

Fix $n\geq3$. The spins $q_x$ are unit vectors in $\mathbb R^n$, and $x$ runs over a square torus of side $R$. Their law is

$$d\mu(q)\propto\exp\Big(-\frac\beta2\sum_{x\sim y}\vert q_x-q_y\vert^2\Big)\prod_xdq_x .$$

The sum runs over the bonds between neighbors, each counted once, and $dq_x$ is the uniform probability on the sphere. The number $\beta$ is the inverse temperature, and it is large. We also let $R\to\infty$, and call the limit the plane.

In the *Langevin dynamics* each spin makes a Brownian motion on its sphere, and it is pushed toward its neighbors. This dynamics leaves the law $\mu$ invariant.

**The remaining stiffness.** At the length one the stiffness is $\beta$. At the length $r$ it is the larger solution $B(r)$ of

$$2\pi B-\log B=2\pi\beta-\log\beta-(n-2)\log r .$$

So it decreases by about $\frac{n-2}{2\pi}$ for each factor $e$ of the length. It is bounded, whatever $\beta$ is, at a small fixed fraction of the length

$$r_\beta=\beta^{-\frac1{n-2}}\exp\Big(\frac{2\pi\beta}{n-2}\Big) .$$

For $n=3$ and $\beta=10$ this is about $2\cdot10^{26}$ lattice units. At $r_\beta$ itself the equation has no solution any more.

## What is proved

All results hold for $n\geq3$ and large $\beta$, with constants which do not depend on $\beta$. They hold on tori whose side is at least of the order $r_\beta$, and many of them in the plane; Theorems C and D need a side which is divisible by the squares that are used. Formulas with $B(r)$ need that this number is large.

**In the first paper:**

- **The stiffness (Theorem B).** Fix a large power of two $L$, and observe the spins on squares of side $L$, $L^2$, $L^3$ and so on. The stiffness of the observed spins is $B(L^j)$, up to a bounded error, for all lengths up to a small fraction of $r_\beta$.

- **The mass (Theorem A).** In the plane the correlations of the spins decay exponentially, at a rate of order $1/r_\beta$. No other observable decays more slowly. The slowest rate among the observables which are invariant under rotations has the same order.

- **The cost of a rotation (Theorem C) and the mobility (Theorem D).** Turn all spins in a square of side $r$ with speed one, in a plane which contains the mean direction of a neighboring square. The part of this motion which a gradient can see has the mean square $B(r)/\beta$ per site, to leading order. The mobility at the length $r$, for waves of momentum zero, is

$$\Big(\frac{B(r)}\beta\Big)^{\frac1{n-2}} ,$$

  up to a relative error of order $B(r)^{-1/3}$.

- **Space and time (Theorem F).** The correlation of two spins at the distance $r$ is $\big(B(r)/\beta\big)^{\frac{n-1}{n-2}}$ to leading order. The correlation of one spin with itself after the time $r^2/\beta$ is the same.

- **The field below the correlation length (Theorem G).** Subtract from the spins their average over a region of size $r$ at the time zero. After rescaling, what is left follows the linear stochastic heat equation in the tangent plane at the direction of this average. The direction is random.

- **Slow observables (Theorem E).** The relaxation time is at least of the order $r_\beta^2/\beta$, even for observables which only see the angles between the spins.

**In the second paper:**

- **The relaxation time (Theorem A).** Its order is exactly $r_\beta^2/\beta$. No observable, however complicated, needs a longer time, up to a constant factor, and some wave of the spins needs a time of this order.

- **The range of the operator (Theorem B).** The inverse of the Helffer–Sjöstrand operator, on gradients, decays exponentially, with the range $r_\beta$. Theorem C gives the time integral of the correlations of a single spin.

![The running quantities](figures/flow.svg)

*The remaining stiffness determines three quantities at each length. The curves are the leading formulas, for* $\beta=12$. *For three components those for the cost of a rotation and for the mobility agree. For more components the mobility decreases more slowly. Close to the length* $r_\beta$ *the stiffness is no longer large, and there these formulas end.*

## The argument, without rigor

**1. Curvature.** Bend the field slowly in one plane. On top of this each spin fluctuates. The fluctuations in the plane of the bend change nothing. In the other $n-2$ directions they move the spin away from the plane, and then the same bend costs less energy. Between the lengths $r$ and $er$ a Gaussian field of stiffness $B$ has fluctuations of variance $\frac1{2\pi B}$ in each direction. So the stiffness changes by

$$-(n-2)\cdot B\cdot\frac1{2\pi B}=-\frac{n-2}{2\pi} .$$

The number $n-2$ is the Ricci curvature of the sphere. For $n=2$ it is zero, and to this order the stiffness does not change.

**2. The length** $r_\beta$. The stiffness $\beta$ is used up after $\frac{2\pi\beta}{n-2}$ factors of $e$. This gives the exponential in $r_\beta$. The next term in the expansion gives the power of $\beta$.

**3. The mean spin.** Fluctuations in all $n-1$ directions make the average of the spins shorter. At the length $r$ its square is $(B(r)/\beta)^{\frac{n-1}{n-2}}$.

**4. The cost of a rotation.** Turn a square of spins. If the average of a small square turns, then this is a change which one can see from outside. If the small square turns around its own average, then nothing seems to happen. So at each length one may forget a part of the motion. The mean square of what is left is $B(r)/\beta$.

**5. The mobility.** The average of the spins moves with a speed proportional to its length. The squared speed, divided by the cost, is

$$\Big(\frac B\beta\Big)^{\frac{n-1}{n-2}}\Big/\frac B\beta=\Big(\frac B\beta\Big)^{\frac1{n-2}} .$$

**6. The end.** Close to the length $r_\beta$ the stiffness is of order one, and squares of this size turn nearly independently. So correlations decay from there on, and the slowest waves relax in the time $r_\beta^2/\beta$.

![The dynamics at three lengths](figures/turning.gif)

*The Langevin dynamics for three components: one spin, and the averages over two squares, at the same times. The average over a larger square is shorter, and it turns more slowly.*

## The operator, with coarse-graining

Steps 4 and 5 are where the proof looks like homogenization.

Let $D$ be the gradient with respect to all spins. The gradient of a function of the spins gives a tangent vector at each site, and this vector depends on the whole configuration. Such an object is called a *one-form*. The **Helffer–Sjöstrand operator** $\mathcal H$ acts on one-forms, and for gradients it satisfies

$$\mathcal HDF=D\mathcal LF ,\qquad\mathbb E\lbrack FG\rbrack=\langle DF,\mathcal H^{-1}DG\rangle\quad\text{if }\mathbb E\lbrack F\rbrack=\mathbb E\lbrack G\rbrack=0 .$$

Here $-\mathcal L$ is the generator of the dynamics. Covariances in space and in time become questions about $\mathcal H$. Here $\mathcal H$ is the Hodge Laplacian of the product of all spheres, weighted by the law of the spins. In the variable $x$ it is a lattice operator. It moves a vector from a site to a neighbor and projects it to the new tangent plane, with a coefficient which depends on the spins. So the spins are the random medium.

We do not know how to compute $\mathcal H^{-1}$. But we can ask what the operator does at the length $r$. In homogenization one solves the equation in a cube with an affine function on the boundary. Here the affine functions are the **rotations**. For an antisymmetric matrix $A$ let $U_A$ be the one-form which turns all spins of a square $Q$ at once, $U_A(x)=Aq_x$. Its cost is

$$\frac1{\vert Q\vert}\min_T\Vert U_A-\delta T\Vert^2 .$$

The one-forms $\delta T$ are the divergences of two-forms, and these are exactly the ones which are orthogonal to all gradients. So the cost is the energy of the part of the rotation which gradients see. The norms are taken in the law of the spins in $Q$, given all spins outside.

| Homogenization | The $O(n)$ model |
|---|---|
| a random medium | the spins |
| a cube | a square $Q$, with the spins outside given |
| an affine function with slope $p$ | the rotation $U_A$ of the square |
| the corrector | the divergence $\delta T$ which is subtracted |
| energy of a cube, subadditive | cost of a rotation, subadditive |
| the dual energy, for lower bounds | the gradient of the mean direction, as a trial function |
| the coarse-grained matrix | $B(r)/\beta$ times a projection |

![Converging and running](figures/coefficients.svg)

*Left: random conductances 1 and 9 on the bonds of a square lattice. The curve is the mean of the least energy per site for affine boundary values. It decreases with the size of the square and converges. Right: the leading formula* $B(r)/\beta$ *for the cost of a rotation. It decreases by nearly the same amount in each factor of the length, and it must be followed to the end.*

There are two differences from homogenization. The coarse-grained coefficient does not converge. It changes with the length: in physics one says that it *runs*. And cutting a square into smaller squares gives no decrease by itself. The decrease comes from a second coarse-graining, that of the spins, which tells which part of a rotation one must keep.

The coarse-graining of the spins does not use the operator. It observes the spins on larger and larger squares and follows their law, as in the work of [OpenAI](https://github.com/openai/math/tree/main/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026) on three and four components. The induction for the spins gives the number $B(r)$. The induction for the operator shows that its coarse-grained matrix is $B(r)/\beta$ times a projection.

## Why this is not a proof

- **The model does not stay the same.** After one step the observed spins have a more complicated energy, with infinitely many terms.
- **Large angles.** Neighbors are nearly parallel, but not everywhere. In a large torus there are always places where they are not.
- **Errors at each step.** The cost of a rotation tends to zero. An error at any step must be small compared with this cost.
- **At the end nothing is small.** Close to the length $r_\beta$ the stiffness is bounded, but this alone does not imply decay.
- **All observables.** An observable may depend on a very rare event. Estimates which hold with high probability say nothing about it.

## How it becomes a proof

| Step | In the argument | In the proof |
|---|---|---|
| [1. Observe the spins](story/1-observations.md) | the same model with less stiffness | one noisy spin for each square, and a density which keeps its form |
| [2. The two coefficients](story/2-coefficients.md) | curvature | the same partition function computed on two tori |
| [3. The cost of a rotation](story/3-rotations.md) | forget what cannot be seen | a second induction, for the operator |
| [4. The mobility](story/4-mobility.md) | speed squared over cost | a trial function which gives the matching bound |
| [5. The mass](story/5-mass.md) | squares turn independently | a rotation is a commutator of two others |
| [6. Space and time](story/6-space-time.md) | the time $r^2/\beta$ belongs to the length $r$ | the operator again, and the limit of the field |
| [7. Every observable](story/7-every-observable.md) | nothing is slower than the slowest waves | follow the gradient of an arbitrary function |
| [8. Bubbles](story/8-bubbles.md) | | for three components the field can wrap around the sphere |

![The structure of the proof](figures/proof-map.svg)

*Orange: steps which use the Helffer–Sjöstrand operator. Blue: the results.*

## What was known

**No order.** [Mermin and Wagner 1966](https://doi.org/10.1103/PhysRevLett.17.1133) excluded a spontaneous magnetization in two dimensions for the quantum Heisenberg model, and [Mermin 1967](https://doi.org/10.1063/1.1705316) gave an argument for classical models. [Dobrushin and Shlosman 1975](https://doi.org/10.1007/BF01609432) proved that every infinite volume state is invariant under rotations, and [McBryan and Spencer 1977](https://doi.org/10.1007/BF01609854) that correlations decay at least like a power.

**Exponential decay.** [Kupiainen 1980](https://doi.org/10.1007/BF01197703) proved it if the number of components is large, depending on the temperature. For every $n\geq3$ and every positive temperature it was proved in 2026, for free boundary conditions, by [OpenAI](https://github.com/openai/math/tree/main/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026) and by [Ding, Huang and Yang](https://arxiv.org/abs/2611.04908).

**The size of the mass.** For $n=4$, OpenAI proved [bounds of the right order](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026) and then the [exact asymptotics](https://github.com/openai/math/tree/main/preprints/Exact-mass-asymptotics-for-the-two-dimensional-O4-lattice-model-October-5-2026) of the mass, and for $n=3$ the [continuum limit](https://github.com/openai/math/tree/main/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026). The observations on squares, the comparison of two tori and the pinning argument in the first paper come from these works. In physics, [Brézin and Zinn-Justin 1976](https://doi.org/10.1103/PhysRevLett.36.691) developed the expansion, and [Hasenfratz, Maggiore and Niedermayer 1990](https://doi.org/10.1016/0370-2693(90)90685-Y) and [Hasenfratz and Niedermayer 1990](https://doi.org/10.1016/0370-2693(90)90686-Z) predicted the exact mass in the continuum, in units of the scale of the renormalization group, first for $n=3,4$ and then for every $n\geq3$.

**The dynamics.** On a fixed cycle, that is, in one dimension, [Caputo, Ott and Shapira 2025](https://doi.org/10.1007/s10955-025-03475-0) proved that for $n\geq3$ the relaxation time in these units stays bounded as $\beta\to\infty$, and that for $n=2$ it grows exponentially if the cycle is long enough. In two dimensions the results on the mobility, on the correlations in time and on the relaxation time are, as far as we know, new for every $n\geq3$.

**The method.** [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) homogenized the operator of [Helffer and Sjöstrand 1994](https://doi.org/10.1007/BF02186817) for convex energies. The second induction follows the coarse-graining of a diffusion in a random drift by [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z).

## What we do not know

- The exact constants for every $n$: the limits of the mass times $r_\beta$ and of the relaxation time divided by $r_\beta^2/\beta$.
- The dynamics at the correlation length itself. Theorem G describes the field only at much shorter lengths, where the limit is Gaussian for a given direction.
- Which observable is the slowest.
- The dynamics at temperatures which are not low.
- A computable constant in the lower bound for the relaxation rate. One step of the proof is by contradiction.

## The formalization

All numbered results of both papers are proved in Lean 4. The library has about 1,800,000 lines. It uses [Mathlib](https://github.com/leanprover-community/mathlib4) and, for some proofs, the public libraries [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess). It contains no unproved statement and uses only the three standard axioms of Lean.

The main theorems are stated, with all definitions, in two files which use nothing but Mathlib: [one for the first paper](lean/Comparator/Stiffness/Challenge.lean) and [one for the second](lean/Comparator/Relaxation/Challenge.lean). In these files the proof is left open on purpose. A separate program checks that the library proves exactly these statements. See the page [**Lean formalization**](lean/README.md).

## What is in this folder

| | |
|---|---|
| [`paper-stiffness/`](paper-stiffness) | the first paper, as [PDF](paper-stiffness/on-model-stiffness-mobility-mass.pdf) and LaTeX |
| [`paper-relaxation/`](paper-relaxation) | the second paper, as [PDF](paper-relaxation/on-model-relaxation-time.pdf) and LaTeX |
| [`story/`](story) | the steps of the proof |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |

For the use of AI and the license see the [front page](../README.md#use-of-ai).
