# Step 5. The measure

[Overview](../README.md) · [← Step 4](4-critical-mass.md) · [Step 6 →](6-response.md)

**In the argument** the correlations are read off from the stiffness and the coupling at each scale. This gives Theorems A, B and C.

## Theorem A: from waves to points

The first induction describes the field at each wavelength. In Fourier space the covariance at the wavelength $\ell_m$ is that of a free field with the stiffness $\nu_m$, up to a relative error of the order $g_m^2$. We want the value of the covariance at each *point* $x$.

This does not follow from the bound alone, because the error could oscillate quickly from one momentum to the next. The paper excludes this with *reflection positivity*. It gives a formula for the Fourier transform of the covariance along lines, and this formula bounds the derivatives of the error. Then one can integrate by parts in the Fourier integral.

Then $\mathbb E\lbrack\varphi(0)\varphi(x)\rbrack\approx G_0(x)/\nu_m$ for $\vert x\vert\approx\ell_m$, and [Step 3](3-one-step.md) gives the correction $\frac1{54\log\vert x\vert}$.

## Theorem B: a coupling which one can measure

The coupling $g_m$ is a parameter in the description of the energy, and there is some freedom in its definition. Theorem B is about a number which is defined by the spins alone: the fourth cumulant of a block average,

$$\tilde g_m=-\frac{\nu_\infty^2}{6I}\Big(\mathbb E\lbrack S_m^4\rbrack-3\mathbb E\lbrack S_m^2\rbrack^2\Big) ,$$

where $S_m$ is the sum of the spins in a block, divided by $\ell_m^3$, and $I$ is an integral which normalizes the first order.

**What is hard.** From some scale on, the two couplings differ by $O(g_m^2)$. This is as large as the change of $g_m$ in one step. So it is not enough to know that $\tilde g_m$ is close to $g_m$.

**What the paper does.** It shows that the *difference* $\tilde g_m-g_m$ changes by at most $O(g_m^3)$ from one scale to the next. For this it compares the same block at two consecutive scales, in two chains of observations with nearly the same coefficients.

## Theorem C: a free field on the same space

First couple the critical field with a Gaussian field of the same covariance. Run two Langevin equations with the *same* noise, one for each field. The difference of the two solutions satisfies an equation in which the noise has disappeared. Its driving term is the nonlinear part of the force, and this has the size of the coupling. The paper does this at each scale, for the conditional law given the next observation, and puts the pieces together from the largest scale to the smallest. In the end it adjusts the amplitude of each wave of the Gaussian field, so that it becomes the free field with the stiffness $\nu_\infty$.

The lower bound for the distance comes from the stiffness. Test both fields with the same smooth function in a cube. At a finite scale the stiffness $\nu_m$ is smaller than $\nu_\infty$, so the critical field has the larger variance. The difference is of the order of the coupling, and so is the difference of the standard deviations. The two fields cannot be closer than this.

## Where to read more

- Paper: Section 10 for Theorems A and C, and Section 11 for Theorem B.
- Lean: [`Statements/S1011`](../lean/Phi44/Statements/S1011). The theorems are stated in [`Statements/P1`](../lean/Phi44/Statements/P1).

---

[Overview](../README.md) · [← Step 4](4-critical-mass.md) · [Step 6 →](6-response.md)
