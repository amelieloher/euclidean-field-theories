# The four-dimensional $\varphi^4$ model at weak coupling

[![Build](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44.yml/badge.svg?branch=main)](https://github.com/amelieloher/euclidean-field-theories/actions/workflows/phi44.yml)

[All five theories](../README.md) · **φ⁴ in dimension four** · [long-range φ⁴](../phi44ep/README.md) · [O(n) model](../sigma-model/README.md) · [Yang–Mills](../yang-mills/README.md) · [KPZ](../kpz-2d/README.md)

**Authors: Scott Armstrong and Amélie Loher**

This folder contains the paper

> *The four-dimensional φ⁴ model at weak coupling* ([PDF](paper/phi44.pdf)),

a guide to its proof, and a [formalization in Lean](lean/README.md).

![The coefficient of the operator, scale after scale](figures/coefficient.gif)

*Left: the coefficient of the Helffer–Sjöstrand operator as a function of the field, at larger and larger scales. It starts as a parabola which is negative near zero, and it becomes flat. Right: the inverse of the coupling grows by nearly the same amount in each step. This is a computation in a simplified model in which all sites of a block share one spin. This page explains how the same thing is proved on the lattice.*

## The problem

Put a real number $\varphi(x)$, a spin, at each site of the lattice $\mathbb Z^4$. Neighboring spins prefer to be equal, and large spins are penalized by a fourth power. At one special temperature the correlations decay so slowly that they are not summable. This is the critical point.

In more than four dimensions the critical field is Gaussian at large scales. This was proved by [Aizenman 1982](https://doi.org/10.1007/BF01205659) and [Fröhlich 1982](https://doi.org/10.1016/0550-3213(82)90088-8). In fewer than four dimensions it is expected to look different. Dimension four is the border. Rescaling alone does not decide whether the interaction grows or decays, and one has to look at the fluctuations. Physicists computed that the interaction disappears, but only like the inverse of the logarithm of the scale.

Such a slow convergence leaves traces at every scale which one can observe. We compute the first of them, for the field and for its dynamics.

## The model

On the infinite lattice the law of the spins is written formally as

$$d\mu(\varphi)\propto\exp\Big(-\sum_x\Big(\tfrac12\vert\nabla\varphi(x)\vert^2+\tfrac\lambda2\varphi(x)^2+\tfrac g4\varphi(x)^4\Big)\Big)\prod_xd\varphi(x) .$$

The number $g\gt0$ is the *coupling*, and it is small. The number $\lambda$ is the *mass*. It must be tuned to its critical value $\lambda_c(g)$, which is negative. The dynamics is the Langevin equation

$$\partial_t\varphi=\Delta\varphi-\lambda_c\varphi-g\varphi^3+\sqrt2\xi$$

with a space-time white noise $\xi$. It leaves the law $\mu$ invariant, and we start it from this law.

## What we prove

All results hold if $g$ is small enough. We write $G_0$ for the Green function of the lattice Laplacian.

- **Theorem A (critical point and two-point function).** There is one critical mass $\lambda_c$. For $\lambda\geq\lambda_c$ there is only one Gibbs measure for which the averages of $\varphi(x)^2$ over balls around the origin stay bounded, for $\lambda\gt\lambda_c$ the correlations are summable, and for $\lambda\lt\lambda_c$ the field is magnetized. At the critical mass

$$\mathbb E\lbrack\varphi(0)\varphi(x)\rbrack=\frac1{4\pi^2\nu_\infty\vert x\vert^2}\Big(1+\frac1{54\log\vert x\vert}+O_g\Big(\frac{\log\log\vert x\vert}{\log^2\vert x\vert}\Big)\Big) .$$

  The number $\nu_\infty=1+\frac g{48\pi^2}+O(g^2)$ is the *stiffness* of the field at large scales.

- **Theorem B (the coupling at a scale).** Average the spins over a block of side $\ell$. If the field were Gaussian, then the fourth cumulant of this average would vanish. So the cumulant, suitably normalized, measures the interaction at the scale $\ell$. Along the scales $\ell_m=b^m$, with a large odd number $b$, and from some scale on, this coupling $\tilde g_m$ satisfies

$$\tilde g_{m+1}=\tilde g_m-\frac{9\log b}{8\pi^2}\tilde g_m^2+O(\tilde g_m^3)\qquad\text{and}\qquad\tilde g_m=\frac{8\pi^2}{9\log\ell_m}(1+o(1)) .$$

- **Theorem C (a free field next to the critical field).** One can construct the critical field and a free field with the stiffness $\nu_\infty$ on the same probability space such that at each wavelength the root mean square of their difference is at most a fraction of the size of the free field, and this fraction is of the order of the coupling at that wavelength. In a fixed cube, the Wasserstein distance between the laws of the field rescaled by $R$ and of the free field is of the order $1/\log R$, and not smaller. It is the quadratic distance in the Sobolev space $H^{-s}$ with $1\lt s\lt2$.

- **Theorem D (dynamics).** Tested against smooth functions, the rescaled dynamics $R\varphi(R^2t,Rx)$ at the critical mass converges in law to a stationary linear stochastic heat equation. It has the stiffness $\nu_\infty$ and a *mobility* $\eta_\infty=1-\frac{\log(4/3)}{8\pi^2}g+o(g)$. Moreover $\eta_\infty\nu_\infty\lt1$: the interaction makes the field relax more slowly.

- **Theorem E (nearly Gaussian).** For a centered Gaussian field, the mean gradient of a function of the spins is the gradient of its linear part. For the critical field this holds up to an error. For a slow function without linear part, which varies at the length $R$, the mean gradient is at most the coupling at this length times the natural size of the gradient.

The stiffness and the mobility can also be measured at a finite length $R$. Then

$$\nu(R)=\nu_\infty\Big(1-\frac{1+o(1)}{54\log R}\Big)\qquad\text{and}\qquad\eta(R)=\eta_\infty\Big(1+\frac{(1+o(1))\log(4/3)}{9\log R}\Big) .$$

The numbers $\frac1{54}$, $\frac{8\pi^2}9$ and $\frac{\log(4/3)}9$ do not depend on $g$. The field forgets how strong its interaction was.

![Stiffness and mobility at the length R](figures/corrections.svg)

*The leading corrections to the stiffness, to the mobility and to their product. They are smaller than one percent, and they decrease very slowly.*

## The operator

How does one follow a random field from scale to scale? The proof does not follow the probability law itself. It follows an operator.

Let $H$ be the energy in the exponent of $\mu$. Let $\partial$ be the gradient with respect to all the spins, and $\partial^{\ast}$ its adjoint with respect to $\mu$. The **Helffer–Sjöstrand operator** is

$$\mathcal H=\partial^{\ast}\partial+H''(\varphi)=\partial^{\ast}\partial-\Delta+\lambda+3g\varphi^2 .$$

It acts on functions $u(\varphi,x)$ of the field and of the site. Covariances are given by its inverse:

$$\mathrm{cov}(F_1,F_2)=\mathbb E\big\lbrack\langle\partial F_1,\mathcal H^{-1}\partial F_2\rangle\big\rbrack .$$

For $F_1=\varphi(0)$ and $F_2=\varphi(x)$ this is the two-point function. The operator also drives the dynamics. The semigroup $e^{-t\mathcal H}$ describes a walker in a moving field. The weight of the walker decreases at the rate $\lambda+3g\varphi(x)^2$ where this number is positive, and it increases where the number is negative. The field itself moves by the Langevin equation.

![A walk in a moving potential](figures/walk.gif)

*A simulation in a plane of the four-dimensional lattice, with coupling one and approximately the critical mass. Left: the potential, blue where it is negative. Right: the square root of the weight of the walker, relative to its largest value in each frame. The potential is negative at most sites. Only the fluctuations of the field make the operator positive.*

So $\mathcal H$ is an elliptic operator with random coefficients. The field $\varphi$ is the random medium, and the Hessian $H''(\varphi)$ is the coefficient. In homogenization one computes the effective coefficients of such an operator at larger and larger scales. We do the same here:

| Homogenization | Here |
|---|---|
| random medium | the field $\varphi$ |
| coefficient field | the Hessian $H''(\varphi)$ |
| a cube of side $\ell$ | an observation of the field at the scale $\ell$ |
| average over the cube | conditional expectation, given the observation |
| energy of a minimizer with given slope | energy of a minimizer with given average |

The paper coarse-grains the operator **twice**. The first time it follows the Hessian from scale to scale. This gives the stiffness, the coupling and the critical mass. The second time it coarse-grains the operator $\mathcal H$ itself up to a length $R$. This gives the mobility and the dynamics.

## The argument, without rigor

**1. Observe the field.** Average the field over blocks of side $b$, multiply by $b$, and add independent Gaussian noise. The new field $\varphi'$ lives on a coarser lattice and has an energy $H_1$ of its own. Its Hessian is again the coefficient of a Helffer–Sjöstrand operator. There is an exact formula for it. If $T$ is the average over blocks times $b$, and the noise has variance one, then

$$\langle h,H_1''(\varphi')h\rangle=\min_u\mathbb E\big\lbrack\vert\partial u\vert^2+\langle u,H''u\rangle+\vert Tu-h\vert^2\ \big\vert\ \varphi'\big\rbrack .$$

The new coefficient is the least energy of the old operator. This is what coarse-graining means.

**2. Two lines lower the coupling.** At a typical field the Hessian at the step $m$ is close to

$$\nu_m(-\Delta)+\text{mass}+3\nu_m^2g_m(\varphi^2-\mathbb E\varphi^2) .$$

It has the same form as at the start, with a new stiffness $\nu_m$ and a new coupling $g_m$. Compute one step to second order in $g_m$. Two quartic vertices which are joined by two lines give a new quartic vertex with the opposite sign. The result is

$$g_{m+1}=g_m-\frac{9\log b}{8\pi^2}g_m^2 .$$

So $1/g_m$ grows linearly in $m$, whatever its value at the start. This is the asymptotic freedom of the model at large distances.

**3. Three lines raise the stiffness.** Two vertices which are joined by three lines give $\nu_{m+1}=\nu_m(1+\frac{3\log b}{128\pi^4}g_m^2)$. The sum of the numbers $g_m^2$ is finite, so $\nu_m$ has a limit $\nu_\infty$. At the scale $\ell$ the later increments are still missing. They add up to the fraction $\frac1{54\log\ell}$. The two-point function at the distance $\ell$ is the free one, divided by the stiffness at that scale. This gives Theorem A.

**4. The mass must be tuned.** In each step the mass is multiplied by about $b^2$. It stays small through all scales only for one value of $\lambda$. This is the critical mass.

**5. A slow wave.** Push the field with a slow, small force. In a linear equation the field would simply follow. Here the cubic term answers with a nonlinear response, which undoes a part of the push. Its relative size is the coupling at the scale of the wave. So the field moves a little more slowly than without the interaction, and again the later scales are missing at a finite length. The number $\log(4/3)$ comes from three Gaussian waves whose momenta add up to zero. Each relaxes at its own rate, and the rates add.

## Why this is not a proof

- **The expansion holds only for typical fields.** Where the field is large, the interaction is not small, and the potential changes the operator by a factor. If a small error is made there, then the next step multiplies it by $b^2$.
- **There are infinitely many scales.** At each of them the error must be renewed at the size $g_m^2$, with a constant which does not grow. It is not enough that it is of higher order.
- **The field at the length $R$ feels all smaller scales.** The nonlinear response to a wave gets contributions from each of them, and the simple bounds lose a constant at every scale.
- **The coupling decays too slowly for crude bounds.** The sum of the $g_m$ diverges. Only the sum of their squares is finite.

## How it becomes a proof

The proof consists of two inductions over the scales. Each page explains what is hard about a step, what the paper does, and where to read more.

| Step | In the argument | In the proof |
|---|---|---|
| [1. Observe the field](story/1-observation.md) | average over blocks | one Markov chain of observations, and an exact formula for the new coefficient |
| [2. Every field](story/2-every-field.md) | ignored | the gain in curvature is remembered as an electrostatic capacity |
| [3. One step](story/3-one-step.md) | two lines and three lines | second order around a Gaussian law, with an error which is renewed |
| [4. The critical mass](story/4-critical-mass.md) | the mass must be tuned | shooting between two walls which come closer |
| [5. The measure](story/5-measure.md) | read off the correlations | reflection positivity, and two dynamics with the same noise |
| [6. The response to a wave](story/6-response.md) | the response has the size of the coupling | the response of the field is that of an earlier observation |
| [7. The mobility](story/7-mobility.md) | three Gaussian waves | an exact equation for the mobility at the length $R$ |
| [8. The dynamics](story/8-dynamics.md) | the equation becomes linear | slow functions, martingales and mixing |

![The structure of the proof](figures/proof-map.svg)

*Orange: steps in which the Helffer–Sjöstrand operator is the main tool. Blue: the results.*

The operator organizes the whole proof, but it is not the only tool. The numbers $\frac{9\log b}{8\pi^2}$ and $\frac{3\log b}{128\pi^4}$ come from a Gaussian computation, and the operator gives the bounds which make this computation rigorous. The critical point is found with correlation inequalities. In the second induction almost everything is done with the operator.

## What was known

**The scaling limit.** [Aizenman 1982](https://doi.org/10.1007/BF01205659) and [Fröhlich 1982](https://doi.org/10.1016/0550-3213(82)90088-8) proved that scaling limits are Gaussian in more than four dimensions. In dimension four this was proved by [Aizenman and Duminil-Copin 2021](https://annals.math.princeton.edu/2021/194-1/p03), for every coupling. Their rate is an unspecified power of the logarithm. [Gunaratnam, Panagiotis, Panis and Severo 2026](https://doi.org/10.4171/JEMS/1647) proved that the transition is continuous, and we use their criterion for uniqueness.

**The renormalization group.** At weak coupling, [Gawędzki and Kupiainen 1985](https://doi.org/10.1007/BF01212281) and [Feldman, Magnen, Rivasseau and Sénéor 1987](https://doi.org/10.1007/BF01206146) controlled the critical field through all scales. [Hara](https://doi.org/10.1007/BF01009035) and [Hara and Tasaki 1987](https://doi.org/10.1007/BF01009036) found the logarithmic corrections near the critical point up to constants. [Bauerschmidt, Brydges and Slade 2014](https://doi.org/10.1007/s10955-014-1060-5) proved the asymptotics of the susceptibility, for any number of components; the paper contains another proof for one component. [Slade and Tomberg 2016](https://doi.org/10.1007/s00220-015-2488-4) proved that the two-point function is $c\vert x\vert^{-2}(1+O(1/\log\vert x\vert))$. These works use block spin transformations, phase space expansions, or a decomposition of the covariance with polymer expansions for the errors. Here the field is observed, and a lower bound for the Hessian at every field takes the place of the expansion.

**The operator.** [Helffer and Sjöstrand 1994](https://doi.org/10.1007/BF02186817) introduced it for convex energies. [Naddaf and Spencer 1997](https://doi.org/10.1007/BF02509796) homogenized it to find the scaling limit of gradient fields, and [Giacomin, Olla and Spohn 2001](https://doi.org/10.1214/aop/1015345600) did this for their dynamics. Quantitative versions are due to [Armstrong and Wu 2022](https://doi.org/10.1002/cpa.22031) and [Armstrong and Dario 2024](https://doi.org/10.1214/23-EJP1072). [Bauerschmidt and Bodineau 2020](https://doi.org/10.1007/s00220-019-03553-x) used it scale by scale for the hierarchical $\varphi^4$ model, where they proved a bound on the spectral gap. The method of coarse-graining comes from [Armstrong and Kuusi 2025](https://doi.org/10.1007/s00222-025-01370-9) and from the work of [Armstrong, Bou-Rabee and Kuusi 2026](https://doi.org/10.1007/s00222-026-01455-z) on a Brownian particle in a random drift.

**The constants.** The numbers $\frac1{54}$ and $\frac{6\log(4/3)-1}{54}$ were known in physics as coefficients of the expansion of the critical exponents just below dimension four; see [Halperin, Hohenberg and Ma 1972](https://doi.org/10.1103/PhysRevLett.29.1548) and [Adzhemyan et al. 2022](https://doi.org/10.1016/j.physa.2022.127530). In dimension four they are the coefficients of $1/\log R$.

## What we do not know

- How small $g$ must be. The proof gives no number.
- Fields with several components. For the susceptibility and the two-point function see the papers of Bauerschmidt, Brydges and Slade and of Slade and Tomberg.
- The dynamics away from the critical point. The paper also does not study the correlation length; for bounds see Hara and Tasaki.
- The spectral gap in a finite box, and the relaxation from a start which is not in equilibrium.
- Whether the numbers which do not depend on $g$ are the same for other lattices and for other interactions.

## The formalization

All numbered results of the paper are proved in Lean 4, with everything they use. The only dependency is [Mathlib](https://github.com/leanprover-community/mathlib4). The library has about 480,000 lines in 3,500 files. It contains no unproved statement and uses only the three standard axioms of Lean.

One does not have to read the library to know what is proved. Two files, which use nothing but Mathlib, state the theorems with all definitions: [one for the measure](lean/Comparator/Static/Challenge.lean) and [one for the dynamics](lean/Comparator/Dynamics/Challenge.lean). A separate program checks that the library proves exactly these statements. See the page [**Lean formalization**](lean/README.md).

## What is in this folder

| | |
|---|---|
| [`paper/`](paper) | the paper, as [PDF](paper/phi44.pdf) and LaTeX |
| [`story/`](story) | the steps of the proof |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |

For the use of AI, the citation and the license see the [front page](../README.md#use-of-ai).
