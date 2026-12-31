# The long-range $\varphi^4$ model just below its critical dimension

[![Build](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44ep.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44ep.yml)

[All five theories](../README.md) · [φ⁴ in dimension four](../phi44/README.md) · **long-range φ⁴** · [O(n) model](../sigma-model/README.md) · [Yang–Mills](../yang-mills/README.md) · [KPZ](../kpz-2d/README.md)

**Authors: Scott Armstrong and Amélie Loher**

This folder contains the paper

> *The long-range φ⁴ model just below its critical dimension* ([PDF](paper/phi44eps.pdf)),

a guide to its proof, and a [formalization in Lean](lean/README.md).

![Two models become alike](figures/alike.gif)

*A simulation of two models near their critical points, on a torus of side 64. On the left the spins take two values, in the middle they take all real values. In the first frame each field is divided by its standard deviation. Then both fields are observed at larger and larger lengths, and both are drawn on one common scale. The two pictures and the two histograms become alike, and even the size of the field is the same. The paper proves this for the scaling limits, if the interaction is close enough to its critical dimension.*

## The problem

Near its critical point, a magnet behaves in a way which does not depend on what it is made of. The susceptibility, for example, grows like a power of the distance to the critical temperature, and very different materials share the same power. The explanation by Wilson and Fisher is the *renormalization group*: if one looks at the system from farther and farther away, then its description changes, and very different descriptions converge to the same one.

In more than four dimensions this common limit is the free field, and the powers are simple numbers. In three dimensions they are not. [Wilson and Fisher 1972](https://doi.org/10.1103/PhysRevLett.28.240) computed them by an expansion in the number $\varepsilon=4-d$, as if the dimension could be a little smaller than four.

There is no lattice in $4-\varepsilon$ dimensions. But there is an honest model with the same small parameter. On the lattice $\mathbb Z^3$ one lets distant spins interact, with a strength which decays like a power of the distance. If the power is chosen well, then three is just below the critical dimension of this interaction. [Fisher, Ma and Nickel 1972](https://doi.org/10.1103/PhysRevLett.29.917) computed the exponents of this model in powers of $\varepsilon$.

We follow the model through all lengths, for every strength of the interaction, and we do the same for its dynamics.

## The model

Let $0\lt\varepsilon\lt1$ and $\alpha=\frac{3+\varepsilon}2$. The operator $(-\Delta)^{\alpha/2}$ on $\mathbb Z^3$ joins all pairs of sites, with a strength of order $\vert x-y\vert^{-3-\alpha}$. For $0\lt g\lt\infty$ the law of the spins is written formally as

$$d\mu(\varphi)\propto\exp\Big(-\tfrac12\langle\varphi,(-\Delta)^{\alpha/2}\varphi\rangle-\sum_x\Big(\tfrac\lambda2\varphi(x)^2+\tfrac g4\varphi(x)^4\Big)\Big)\prod_xd\varphi(x) .$$

The *coupling* $g$ can be any positive number. The *mass* $\lambda$ is tuned to its critical value $\lambda_c(g)$, below which the model is magnetized. We also allow $g=\infty$. This is the Ising model, in which each spin has only the two values $\pm\sqrt b$, and the number $b$ is tuned to its critical value in place of $\lambda$.

For finite $g$ the dynamics is the Langevin equation

$$\partial_t\varphi=-(-\Delta)^{\alpha/2}\varphi-\lambda_c\varphi-g\varphi^3+\sqrt2\xi$$

with a space-time white noise $\xi$, started from the critical law.

If one rescales the field so that the quadratic part stays the same, then at the length $R$ the coupling is multiplied by $R^\varepsilon$. So the interaction grows, but slowly. For $\varepsilon=0$ the model would be in its critical dimension, like the [model with nearest neighbors in dimension four](../phi44/README.md).

## What we prove

All results hold for $0\lt\varepsilon\lt\varepsilon_{\ast}$ with an absolute number $\varepsilon_{\ast}$, and for **every** coupling, for the measure with $0\lt g\le\infty$ and for the Langevin dynamics with $0\lt g\lt\infty$. The exponents and the limits do not depend on $g$. The length from which on they are visible does.

- **Theorem A (the running coupling).** The interaction at the length $R$ can be measured by one number $g_R$, the normalized fourth cumulant of the field. From an absolute length on, it is small, whatever $g$ is. From a larger length on, which depends on $g$, it satisfies

$$R\partial_Rg_R=\varepsilon g_R-\Big(\frac9{2\pi^2}+O(\varepsilon)\Big)g_R^2+O(g_R^3)\qquad\text{and}\qquad g_R=\frac{2\pi^2}9\varepsilon+O(\varepsilon^2) .$$

- **Theorem B (two-point function).** The correlations decay like those of the free field, $\mathbb E\lbrack\varphi(0)\varphi(x)\rbrack\approx\vert x\vert^{\alpha-3}$. But the sum of the field over a block of side $R$, divided by $R^{(3+\alpha)/2}$, is not Gaussian. Its variance is of order one, and its fourth cumulant is negative and of the order of $g_R$.

- **Theorems C and D (one limit).** The rescaled critical field $R^{(3-\alpha)/2}\varphi(Rx)$ converges in law, as a random distribution, to a field $\Phi$ on $\mathbb R^3$ which depends only on $\varepsilon$. It is the same for all couplings and for the Ising model. Its law is invariant under translations and rotations, and under dilations if one multiplies by the power of the scale which belongs to them. It is not Gaussian, and its covariance is $\mathcal A(\varepsilon)(-\Delta)^{-\alpha/2}$ with

$$\mathcal A(\varepsilon)=1-\frac{8\pi}{405}\varepsilon^2+o(\varepsilon^2) .$$

- **Theorem E (critical exponents).** There is a number $\nu=(\alpha-\frac\varepsilon3)^{-1}+O(\varepsilon^2)$ such that the following holds as $t\downarrow0$. At the mass $\lambda_c+t$ the susceptibility and the specific heat diverge like powers of $t$ with the exponents $\alpha\nu$ and $2-3\nu$. At the mass $\lambda_c-t$ the magnetization vanishes like a power with the exponent $\frac{3-\alpha}2\nu$. This holds in the sense of quotients of logarithms.

- **Theorems F, G and H (dynamics).** The critical dynamics exists in infinite volume. A smooth packet of waves of lengths near $L$ loses half of its correlation in the time $L^{z+o(1)}$, where $z$ depends on $\varepsilon$ and not on $g$, and

$$z=\alpha+\gamma_2\varepsilon^2+O\Big(\frac{\varepsilon^2}{\log(1/\varepsilon)}\Big) ,\qquad\gamma_2=0.0463\ldots$$

  In a free field a wave of length $L$ needs the time $L^\alpha$. So the interaction makes the critical field slower, and it changes the power. For Ising spins the same is proved for the heat-bath dynamics (Theorem A.1).

![The running coupling](figures/coupling.svg)

*The equation of Theorem A without its error terms. All starting values lead to the same number. Without the term with* $\varepsilon$ *the coupling would decay to zero, as in dimension four.*

## The argument, without rigor

**1. Cut the interaction.** To look at the field at the length $R$, one forgets the part of the interaction beyond the distance $R$. The short waves stay, and nothing is integrated out. As $R$ grows, one adds more and more of the interaction. This gives a differential equation in $R$ for all correlations.

**2. Two lines lower the coupling.** From $R$ to $eR$ the coupling is multiplied by $e^\varepsilon$. Two quartic vertices which are joined by two lines give a quartic vertex with the opposite sign, and this subtracts $\frac9{2\pi^2}g_R^2$. The two effects balance at $\frac{2\pi^2}9\varepsilon$.

**3. The mass is unstable, everything else is stable.** A mass which is a little too large grows from one length to the next. For exactly one value it stays balanced. All other deviations shrink, except that of the coupling, which moves to its limit as above. So at large lengths the critical law is determined by one number, and this number converges to a limit which does not depend on $g$.

**4. The exponents.** Move the mass away from its critical value by $t$. The deviation grows like $R^{\alpha-\varepsilon/3}t$. The correction $\frac\varepsilon3$ comes from the same two lines as before, but with a third of the pairings. The deviation becomes large at the length $R=t^{-\nu}$. There one reads off the susceptibility and the other quantities.

**5. A slow wave.** Now push the field with a slow force. The cubic term remembers the values of the field a short time ago, and this memory resists the push. In each factor $e$ of lengths the resistance grows by the fraction $\gamma_2\varepsilon^2$. In dimension four the coupling decays and the sum of these fractions is finite. Here the coupling stays at a positive value at every length. The factors multiply, and the resistance at the length $L$ is $L^{\gamma_2\varepsilon^2}$.

![The dynamic exponent](figures/exponent.svg)

*Left: the number* $\gamma_2$ *is an integral over three waves whose momenta add up to zero, that is, over the shapes of triangles. Right: the resistance as a function of the length, to leading order. For* $\varepsilon=0.1$ *it doubles only after about 1,500 factors of* $e$. *This is far beyond the reach of a direct simulation.*

## Where the operator enters

In the [companion paper on dimension four](../phi44/README.md) the whole proof is organized by the Helffer–Sjöstrand operator. Here this is true for the dynamics only. The results on the measure, Theorems A to E, use other tools. For the Ising model the energy is not a smooth function of the spins, so there is no Hessian to start with. But without a source, the cumulants have alternating signs, and the signs do much of what lower bounds for the Hessian do in dimension four.

For the dynamics we coarse-grain an elliptic operator again. Let $\mathcal L$ be the generator of the Langevin dynamics. It is a second order elliptic operator, whose variable is the whole field. If one applies the gradient $\partial$ with respect to the spins to a function $\psi$ of the field, one gets the **Helffer–Sjöstrand operator**

$$-\partial\mathcal L\psi=\mathcal H\partial\psi ,\qquad\mathcal H=\partial^{\ast}\partial+(-\Delta)^{\alpha/2}+\lambda+3g\varphi^2 .$$

It turns questions about covariances into questions about an elliptic equation. The potential $3g\varphi(x)^2$ depends on the field, so the operator has random coefficients. In homogenization one replaces such coefficients by effective ones. The dictionary is this:

| Homogenization | Here |
|---|---|
| a particle in a random medium | a slow wave in a random field |
| the medium at large scales | the field at the lengths above $\rho$ |
| diffusivity of a cube | mobility at the length $\rho$, given the field at larger lengths |
| energy of a corrector | least energy of a response, at a given rate |
| the environment is worse than average | the *quenched* relaxation time |
| average over the environment | the *annealed* mobility |

There is one important difference. In homogenization the effective coefficient converges at large scales. Here each length changes the mobility by nearly the same factor, and what one gets is a power law.

![The identity between two lengths](figures/two-scale.svg)

*The basic identity of the second half of the paper, computed for a single Ising spin. The average flux, given an observation at the length* $\rho$, *equals the response, given the observation, times the rate, plus two error terms. Right: at a long length the errors are small, and the flux is close to the response.*

## Why this is not a proof

- **The start.** If $g$ is of order one or infinite, then the equation of the coupling is false at short lengths.
- **The equations do not close.** The equation for each correlation contains a correlation of more points.
- **Large fields.** The law must be controlled for every value of the field at large lengths, not only for typical ones.
- **The environment moves.** The field at large lengths is not frozen while the short waves relax.
- **Rare environments.** Some environments could be much slower than the average, and their effect could add up over infinitely many lengths.

## How it becomes a proof

The proof has two parts, and each is an induction over the lengths.

| Step | In the argument | In the proof |
|---|---|---|
| [1. Signs](story/1-signs.md) | the equations are cut off | correlations with alternating signs, for every coupling |
| [2. The coupling](story/2-coupling.md) | the coupling is small | an inequality of Simon and Lieb, and a first induction |
| [3. The critical mass](story/3-critical-mass.md) | exactly one mass stays balanced | shooting |
| [4. One limit](story/4-one-limit.md) | everything else shrinks | one linear equation for the difference of two critical laws |
| [5. Two lengths](story/5-two-lengths.md) | the environment is frozen | an exact identity, which contains its motion |
| [6. The worst environment](story/6-worst-environment.md) | the environment is averaged | a second induction: no environment is much slower than the average |
| [7. The exponent](story/7-exponent.md) | the factors multiply | long blocks of lengths, and two bounds with the same constant |

![The structure of the proof](figures/proof-map.svg)

*Orange: steps in which the operator is coarse-grained. Blue: the results.*

## What was known

**The fixed point.** [Bleher and Sinai 1975](https://doi.org/10.1007/BF01608331) and [Collet and Eckmann 1978](https://doi.org/10.1007/BFb0017107) studied hierarchical models. For the corresponding model in the continuum $\mathbb R^3$ with a cutoff, [Brydges, Mitter and Scoppola 2003](https://doi.org/10.1007/s00220-003-0895-4) constructed the fixed point of the renormalization group in a small ball, and [Abdesselam 2007](https://doi.org/10.1007/s00220-007-0352-x) constructed a trajectory which leads to it from the free field. [Slade 2018](https://doi.org/10.1007/s00220-017-3024-5) and [Lohmann, Slade and Wallace 2017](https://doi.org/10.1007/s10955-017-1904-x) treated the lattice model, also for several components. They computed the exponents of the susceptibility and of the specific heat to first order in $\varepsilon$, and bounded the critical two-point function. In these works the coupling starts in a small interval around its limit. [Abdesselam 2018](https://doi.org/10.1134/S2070046618040015) conjectured that the scaling limit is the same for an interval of couplings and for Ising spins.

**All couplings.** [Aizenman and Fernández 1988](https://doi.org/10.1007/BF00398169) proved that some exponents of long-range models differ from their values above the critical dimension at most by a multiple of $\varepsilon$. That limits are Gaussian above and in the critical dimension was proved by [Aizenman 1982](https://doi.org/10.1007/BF01205659), [Fröhlich 1982](https://doi.org/10.1016/0550-3213(82)90088-8), [Aizenman and Duminil-Copin 2021](https://annals.math.princeton.edu/2021/194-1/p03) and, for long-range interactions, by [Panis 2026](https://doi.org/10.1214/25-AOP1782). Two inequalities in the paper are adapted from preprints of [Huang](https://hexagonmath.org/abs/2612.01421) ([second preprint](https://hexagonmath.org/abs/2612.02399)).

**The dynamics.** [Halperin, Hohenberg and Ma 1972](https://doi.org/10.1103/PhysRevLett.29.1548) computed the dynamic exponent to second order in $4-d$, and [Suzuki and Igarashi 1973](https://doi.org/10.1143/PTP.49.1070) did this for long-range interactions. Theorem H confirms their number. [Halperin 1973](https://doi.org/10.1103/PhysRevB.8.4437) showed that the critical field is not faster than a free field. [Lubetzky and Sly 2012](https://doi.org/10.1007/s00220-012-1460-9) proved a polynomial bound for the relaxation time of the critical Ising model in the plane, and [Bauerschmidt and Dagallier 2024](https://doi.org/10.1002/cpa.22172) proved such bounds above the critical dimension. As far as we know, at a critical point of positive temperature the exponent $z$ was known to exist only where it has the value of the free field.

**The method.** [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) were the first to homogenize the operator of [Helffer and Sjöstrand 1994](https://doi.org/10.1007/BF02186817). The idea that the mobility is a coefficient which one follows from length to length comes from the work of [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z) on a Brownian particle in a random drift. There the environment is given. Here it is the field itself.

## What we do not know

- How small $\varepsilon$ must be. The proof gives no number, and $\varepsilon=1$ is far out of reach.
- Whether the susceptibility is comparable to a power, and not only in the sense of logarithms. The same question is open for the relaxation time.
- Whether the limit $\Phi$ is invariant under conformal maps.
- The exponents to higher order in $\varepsilon$. We identify the first correction of each.
- Fields with several components, for all couplings.
- The relaxation from a start which is not in equilibrium.

## The formalization

All numbered results of the paper are proved in Lean 4, with everything they use. The only exception is one sentence of Lemma A.2 in the appendix, which nothing else uses; see the [differences from the paper](lean/docs/differences.md). The only dependency is [Mathlib](https://github.com/leanprover-community/mathlib4). The library has about 370,000 lines in 2,400 files. It contains no unproved statement and uses only the three standard axioms of Lean.

One does not have to read the library to know what is proved. Two files, which use nothing but Mathlib, state the theorems with all definitions: [one for the measure](lean/Comparator/Static/Challenge.lean) and [one for the dynamics](lean/Comparator/Dynamics/Challenge.lean). A separate program checks that the library proves exactly these statements. See the page [**Lean formalization**](lean/README.md).

## What is in this folder

| | |
|---|---|
| [`paper/`](paper) | the paper, as [PDF](paper/phi44eps.pdf) and LaTeX |
| [`story/`](story) | the steps of the proof |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |

For the use of AI, the citation and the license see the [front page](../README.md#use-of-ai).
