# The KPZ equation in dimension two

[![Build](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/kpz-2d.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/kpz-2d.yml)

[All five theories](../README.md) · [φ⁴ in dimension four](../phi44/README.md) · [long-range φ⁴](../phi44ep/README.md) · [O(n) model](../sigma-model/README.md) · [Yang–Mills](../yang-mills/README.md) · **KPZ**

This folder contains three papers,

> 1. *Weak coupling for the KPZ equation in two space dimensions*, by Scott Armstrong and Amélie Loher ([PDF](paper-weak/KPZ-weak.pdf)),
> 2. *Strong coupling for the KPZ equation in two space dimensions* ([PDF](paper-strong/KPZ-strong.pdf)),
> 3. *Weak and strong coupling for the critical two-dimensional stochastic heat flow* ([PDF](paper-shf/KPZ-SHF.pdf)),

a guide to their proofs, and a [formalization in Lean](lean/README.md).

![Two growing interfaces](figures/interface.gif)

*Two simulations of a growing interface, seen from above, with the same noise. Red is high and blue is low. Left: the effective coupling is small, and the height looks like a Gaussian field. Right: it is large, and the interface consists of domes which are separated by valleys. In dimension two an interface with weak noise looks like the left picture at small scales. The papers follow it from there to the scale at which the coupling is no longer small, and beyond.*

## The problem

An interface grows because particles are deposited on it at random. It is smoothed by surface tension, and its tilted parts grow faster than the flat ones. [Kardar, Parisi and Zhang 1986](https://doi.org/10.1103/PhysRevLett.56.889) proposed the equation

$$\partial_th=\nu\Delta h+\frac\lambda2\vert\nabla h\vert^2+\sqrt D\xi$$

for its height $h$, with a white noise $\xi$ in space and time. How rough is the interface at large scales?

In dimension two the equation looks the same at every scale. The numbers $\nu$, $\lambda$ and $D$ enter only through

$$v=\frac{\lambda^2D}{8\nu^3} ,$$

the *strength* of the noise, and rescaling does not change it. Physicists computed that the strength which one sees at a scale $R$ nevertheless changes slowly with $R$. It grows, and its inverse decreases like a logarithm of $R$. After a very long range of scales it is no longer small, and then their computation stops.

This is the same behavior as for the coupling of the quarks in [Yang–Mills theory](../yang-mills/README.md), and the opposite of that in the [φ⁴ model](../phi44/README.md).

## The model

With $H=\frac\lambda{2\nu}h$ and a change of the unit of time, the equation is

$$dH=\tfrac12\big(\Delta H+\vert\nabla H\vert^2-w(0)\big)dt+dW .$$

The noise $dW$ is white in time. White noise in space is too rough in dimension two, so it is smoothed over a short length $\varepsilon$. Its covariance in space is $w$, a radial bump of width $\varepsilon$ and of integral $v$. The equation is posed on a torus of side $L$, and we look at the *stationary* height, the one which has been growing forever. Its law is stationary up to the addition of constants.

We write

$$R_{\ast}=\varepsilon e^{2\pi/v} .$$

This length does not appear in the equation. For $v=\frac1{10}$ it is $2\cdot10^{27}$ times larger than $\varepsilon$.

How can one measure the strength at a scale $R$? Smooth the height over the distance $R$. The smoothed height at a point is a nonlinear average of the height, and its weights are a probability density. The effective diffusivity $\mathsf N_R$ is the mean square displacement under this density, compared with that under the heat kernel. For the effective noise $\mathsf Q_R$, let the interface evolve for a time $R^2$, smooth it, and take its average over the torus. The variance of this average, for a given height at the beginning, is $\mathsf Q_RR^2/L^2$. The *effective coupling* is

$$g_R=\frac{\mathsf Q_R}{\mathsf N_R^3} ,$$

the same formula as for $v$. For the linear equation it is $v$ for every $R$.

## What is proved

**At weak coupling (first paper).**

- **Theorem A (the flow of the coupling).** Let $\varepsilon\leq R\leq L$, and suppose that the predicted coupling $u_R$ at the length $R$, which is defined below, is smaller than some number which does not depend on $v$. Then

$$\Big\vert\frac1{g_R}-\Big(\frac1v-\frac1{2\pi}\log\frac R\varepsilon\Big)\Big\vert\leq C .$$

  Each doubling of $R$ lowers $1/g_R$ by $\frac{\log2}{2\pi}$, with an error. If the torus is large, then there are about $1/v$ doublings, and the sum of all errors is bounded.

- **Theorem B (a second way to measure it).** One can also read an effective nonlinearity from the asymmetry of the dynamics under the reversal of time. The coupling which is computed from it follows the same flow.

**At strong coupling (second paper).** Now $v$ is only bounded, and the scale is larger than $R_{\ast}$. Lengths are measured in units of $R_{\ast}$ and times in units of $R_{\ast}^2$.

- **Theorem A (growth of the fluctuations).** Let the interface grow from a point for the time $T$, with both ends smoothed, and let $A(T)$ be one plus the standard deviation of its height above this point. It grows at least like a small power of $T$. It grows at most like $T^{\frac12-\delta}$ for some $\delta\gt0$.
- **Theorem B (the coupling stops growing).** Let the torus be large compared with $\sqrt{TA(T)}$, where $T=R^2$. The effective diffusivity is of the order $A(T)$, the effective noise is of the order $A(T)^3$, and the coupling $g_R$ stays between two positive constants.
- **Theorem C (one stationary height).** The rescaled interface has limits along subsequences. In each limit, two solutions with the same noise which started long ago with different initial heights agree on bounded sets, up to one constant. The initial heights must grow more slowly than linearly at infinity.

Together these results describe the coupling at all scales, on tori which are large enough for the scale $R$,

$$\Big\vert\frac1{g_R}-\Big(\frac1v-\frac1{2\pi}\log\frac R\varepsilon\Big)_+\Big\vert\leq C .$$

**In the critical window (third paper).** Let $\varepsilon\to0$ and tune $v\to0$ such that $R_{\ast}$ stays fixed. In this limit the equation for $e^H$ becomes the *critical stochastic heat flow* of [Caravenna, Sun and Zygouras 2023](https://doi.org/10.1007/s00222-023-01184-7), a random flow of measures. The paper constructs a random measure whose law is stationary for this flow, up to a constant factor. Its coupling follows the formula above at every scale, with $\frac1{2\pi}\log\frac{R_{\ast}}R$ in place of the inner bracket. It is weak at small scales and of order one at large scales. The paper also describes the flow at large times.

![The inverse coupling](figures/flow.svg)

*Left: the inverse coupling for* $v=\frac1{10}$. *What is proved is that it stays in a band around the line. The width of the band is not explicit, and the picture shows it schematically. Right: the same line for three values of* $v$, *in units of* $R_{\ast}$. *As* $v\to0$ *the starting point moves away, and the line remains. It describes the critical flow.*

## The argument, without rigor

**1. Two particles.** Look at the interface through a window of radius $R$: let it evolve without noise for the time $R^2$. The smoothed height at a point depends on the height below it through a weight, and this weight is a probability density. Think of it as the law of a particle. The noise acts on the smoothed height through this weight. So the variance which the noise creates counts how often two particles, drawn from the same density, are closer than $\varepsilon$.

**2. They attract.** For two free particles this gives the strength $v$, in the right units. But the noise also changes the weight. Two particles which are close feel the same noise, and on average this favors pairs which are close. The effect is an attraction of range $\varepsilon$ and strength $v$.

**3. They return.** A pair which meets once meets again. In dimension two it does so equally often on every scale, with the weight $\frac1{2\pi}$ for each unit of $\log R$. To leading order the returns add up to a geometric series,

$$u_R=v\sum_{j\geq0}\Big(\frac v{2\pi}\log\frac R\varepsilon\Big)^j ,\qquad\text{so that}\qquad\frac1{u_R}=\frac1v-\frac1{2\pi}\log\frac R\varepsilon .$$

So from far away the interface looks like one with noise of strength $u_R$. This is the flow.

**4. The end of the flow.** When $u_R$ is of order one, the two particles bind. The particle no longer spreads like a free one. It searches for favorable regions, and there are always better ones farther away. A path over a time $T$ can gain about $A(T)$ in this way. Going to the distance $r$ costs $r^2/T$, so it goes as far as $\sqrt{TA(T)}$.

**5. The powers cancel.** The spread of the particle is the diffusivity, so $\mathsf N_R\approx\frac{TA}T=A$. The noise is a variance $A^2$ on an area $TA$, divided by $T$. So $\mathsf Q_R\approx A^3$, and $\mathsf Q_R/\mathsf N_R^3$ is of order one.

![Pairs of particles in a simulation](figures/pairs.svg)

*Step 2 in a simulation. The dots show how many pairs of particles have a given distance, compared with free particles. Close pairs are more frequent. The lines are a numerical version of the first-order formula of the first paper, for the torus of the simulation.*

## The operator, with coarse-graining

The density of the particle solves a **Helffer–Sjöstrand equation**. Let $\Phi$ be a smooth function of the height, and let $n_t(h,y)$ be the derivative of $\mathbb E\lbrack\Phi(H_t)\vert H_0=h\rbrack$ with respect to $h(y)$. Then

$$\partial_tn=\mathcal Ln+\tfrac12\Delta_yn-\nabla_y\cdot(n\nabla h) .$$

Here $\mathcal L$ is the generator of the growing interface. So the operator describes a particle at the position $y$ which diffuses, and which is carried by the slope $\nabla h$ of the interface, while the interface itself evolves. The interface is the random medium. As in the other theories, a variance is an energy of this equation. For the smoothed height, for example,

$$\mathrm{Var}\lbrack\Phi(H_t)\vert H_0\rbrack=\int_0^t\mathbb E\Big\lbrack\iint w(y-z)n_s(y)n_s(z)dydz\ \Big\vert\ H_0\Big\rbrack ds ,$$

where $n_s$ is evaluated at the height $H_{t-s}$.

For the weights of the smoothed height the drift $\nabla h$ can be removed by an exact identity. The most important part of what is left is an attraction $w$ between two particles in the same medium, and this is what is coarse-grained. In a disk of radius $R$ solve the problem

$$-u_R=\min\Big\lbrace\int_{\vert z\vert\lt R}\big(\vert\nabla f\vert^2-wf^2\big)dz\ :\ f=1\text{ for }\vert z\vert=R\Big\rbrace ,$$

where $z$ is the distance vector of the two particles. The number $u_R$ is the effective strength of the attraction at the distance $R$. As long as it is finite, it satisfies the flow of step 3 exactly, if one starts at $u_\varepsilon=v+O(v^2)$ in the place of $v$:

$$\frac1{u_R}=\frac1{u_\varepsilon}-\frac1{2\pi}\log\frac R\varepsilon .$$

The renormalization step replaces the attraction of range $\varepsilon$ and strength $v$ by one of range $r$ and strength $u_r$.

| Homogenization | The KPZ equation |
|---|---|
| a random medium | the stationary interface |
| the coefficients | the attraction $w$ between two particles |
| a cube of side $R$ | a disk of radius $R$ for the relative position |
| a function with slope $p$ on the boundary | a function equal to one on the boundary |
| the energy of the cube, a matrix | the number $u_R$ |
| the corrector | the minimizer, which carries the logarithm |
| the energy of a larger cube is at most the average for its parts | an exact formula for $1/u_r$ |
| the coefficients converge | the attraction grows, and the procedure stops when it is of order one |

![The coarse-graining step](figures/step.gif)

*The attraction inside the small blue disk is replaced by a stronger one on the orange ring. Outside the ring the minimizers agree, and a pair of particles at a larger distance does not see the difference.*

In short: in homogenization one coarse-grains the medium in which one particle moves. Here one coarse-grains the force between two particles which move in the same medium.

The operator is the tool of the first paper. At strong coupling there is no small number, and the second paper uses the positivity of $e^H$ and geometric arguments with random paths. The third paper takes the limit of both.

## Why this is not a proof

- **More than two particles.** The density always has mass one. This brings a third and a fourth particle into the equation for a pair, and then more. The equations do not close.
- **The density is random.** An average over pairs is not enough. One needs bounds on all moments, at a coupling of order $u_R$ and for any number of scales.
- **The law is not known.** The law of the stationary interface at the scale $R$ is not known before one has followed the flow. One has to show that it does not matter.
- **Many steps.** There are about $1/v$ doublings, and an error of the size $u_R$ in each of them would destroy the result.
- **At strong coupling** the idea that a path picks the best region is plausible, but averaging over many regions could remove the fluctuations.

## How it becomes a proof

| Step | In the argument | In the proof |
|---|---|---|
| [1. The operator](story/1-operator.md) | two particles | the equation for the density, and the exact identity which removes the drift |
| [2. Two particles](story/2-two-particles.md) | the returns add up | a minimization, solved exactly |
| [3. The energy bound](story/3-energy.md) | close pairs are rare | stationarity, on one scale |
| [4. The coarse-graining step](story/4-step.md) | from far away one does not see the range | regularity for a pair of particles |
| [5. The flow](story/5-flow.md) | small errors | an expansion to second order, and a sum which telescopes |
| [6. Strong coupling](story/6-strong.md) | a path searches for good regions | a contradiction if the fluctuations did not grow |
| [7. One stationary height](story/7-meeting.md) | | optimal paths meet, although the plane has room to avoid it |
| [8. The critical window](story/8-critical.md) | the line remains | bounds which do not depend on $\varepsilon$ |

![The structure of the proofs](figures/proof-map.svg)

*Orange: steps which use the Helffer–Sjöstrand operator. Blue: the results.*

## What was known

**Physics.** The flow is due to Kardar, Parisi and Zhang and to [Medina, Hwa, Kardar and Zhang 1989](https://doi.org/10.1103/PhysRevA.39.3053). [Nattermann and Tang 1992](https://doi.org/10.1103/PhysRevA.45.7156) discussed the length at which it ends. What is known beyond this length comes from simulations, for example those of [Kelling and Ódor 2011](https://doi.org/10.1103/PhysRevE.84.061150) and [Pagnani and Parisi 2015](https://doi.org/10.1103/PhysRevE.92.010101). In these simulations the fluctuations grow like $t^{0.24}$ in time and like $r^{0.39}$ in space, and there is no accepted explanation of these numbers.

**Below the critical window.** In the mathematical literature one mostly fixes the scale and lets $\varepsilon\to0$, with a noise that is tuned to zero. The scaling is due to [Bertini and Cancrini 1998](https://doi.org/10.1088/0305-4470/31/2/019). [Caravenna, Sun and Zygouras 2017](https://doi.org/10.1214/17-AAP1276) found the critical value. Below it the height, centered and divided by $\sqrt v$, converges to the solution of a linear equation with a stronger noise. [Chatterjee and Dunlap 2020](https://doi.org/10.1214/19-AOP1382) proved that there are limits for a weak noise, and that they are not given by the original linear equation. [Gu 2020](https://doi.org/10.1007/s40072-019-00144-8) found the limit for a weak noise, and [Caravenna, Sun and Zygouras 2020](https://doi.org/10.1214/19-AOP1383) in the whole range. [Dunlap and Graham](https://arxiv.org/abs/2308.11850) treat a nonlinear heat equation by a renormalization flow for the solution.

**At the critical value.** [Gu, Quastel and Tsai 2021](https://doi.org/10.2140/pmp.2021.2.179) computed all moments. [Caravenna, Sun and Zygouras 2023](https://doi.org/10.1007/s00222-023-01184-7) constructed the limit, for polymers on a lattice. [Tsai](https://arxiv.org/abs/2410.14657) characterized it by a few properties and proved that the equation converges to it. The logarithm of the flow is studied by [Berger et al.](https://arxiv.org/abs/2610.31614)

**With a fixed noise.** For polymers on a lattice, [Lacoin 2010](https://doi.org/10.1007/s00220-009-0957-3) proved that the free energy is negative at every temperature, and [Berger and Lacoin 2017](https://doi.org/10.1214/15-AIHP721) found how fast it vanishes at high temperature. Sharper bounds are due to [Berger, Caravenna and Turchi](https://arxiv.org/abs/2508.02478) and [Berger and Nakajima](https://arxiv.org/abs/2605.30707). These results see the length $R_{\ast}$ from the other side. The upper bound on the fluctuations uses a method which was developed for first-passage percolation; see [Basu, Sidoravicius and Sly](https://arxiv.org/abs/2604.01214) and [Armstrong and Bou-Rabee](https://arxiv.org/abs/2610.42124).

**The operator.** [Helffer and Sjöstrand 1994](https://doi.org/10.1007/BF02186817) and [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) used it for equilibrium measures, where the dynamics is reversible. The growing interface is not reversible. The coarse-graining follows [Armstrong and Kuusi 2025](https://doi.org/10.1007/s00222-025-01370-9), on elliptic equations with random coefficients, and [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z), where a particle is carried by a random drift that does not change in time.

## What we do not know

- How $A(T)$ grows. The papers do not prove that it is a power of $T$, and they give no value for the exponent.
- Whether the coupling converges at strong coupling. It stays between two constants, and this is all we know.
- Whether the rescaled interface has only one limit. The same question is open for the stationary measure of the critical flow.
- The constants. The papers do not say how small the coupling must be.
- The transition region is covered only by bounds up to constants. There is no formula there.

## The formalization

The results of the three papers are stated and proved in Lean 4. The library has about 430,000 lines, and its only dependency is [Mathlib](https://github.com/leanprover-community/mathlib4). It contains no unproved statement, and it uses only the three standard axioms of Lean. Some auxiliary results have a weaker form in Lean than in print; they are listed in the [differences from the papers](lean/docs/differences.md).

There is one restriction for the third paper. The critical flow is known to be unique by a theorem of [Tsai](https://arxiv.org/abs/2410.14657), which is not formalized. The Lean theorems are about every limit of the equation as $\varepsilon\to0$. A few statements which need the uniqueness contain it as an assumption.

The main theorems are stated once more in files which use nothing but Mathlib, with the proofs left open on purpose: [weak coupling](lean/KPZChallenges/Weak/Challenge.lean), [strong coupling](lean/KPZChallenges/Strong/Challenge.lean), and three files for the critical flow, on the [coupling](lean/KPZChallenges/SHF/Challenge.lean), the [fluctuations](lean/KPZChallenges/SHFFluct/Challenge.lean) and the [polymer](lean/KPZChallenges/SHFPolymer/Challenge.lean). A separate program checks that the library proves exactly these statements. See the page [**Lean formalization**](lean/README.md).

## What is in this folder

| | |
|---|---|
| [`paper-weak/`](paper-weak) | the first paper, as [PDF](paper-weak/KPZ-weak.pdf) and LaTeX |
| [`paper-strong/`](paper-strong) | the second paper, as [PDF](paper-strong/KPZ-strong.pdf) and LaTeX |
| [`paper-shf/`](paper-shf) | the third paper, as [PDF](paper-shf/KPZ-SHF.pdf) and LaTeX |
| [`story/`](story) | the steps of the proofs |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |

For the use of AI, the citation and the license see the [front page](../README.md#use-of-ai).
