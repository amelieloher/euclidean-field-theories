# Step 2. The coupling

[Overview](../README.md) · [← Step 1](1-signs.md) · [Step 3 →](3-critical-mass.md)

**In the argument** the coupling is small. Here is why this is true from an absolute length on, whatever the coupling of the model is.

![The running coupling](../figures/coupling.svg)

*The equation for the coupling, without its error terms.*

## The start

How can the Ising model, with its infinite coupling, become weakly coupled? The first reason is an inequality. Up to absolute constants, the coupling $g_R$ is

$$\frac{R^\varepsilon}{\frac1{3g}+\sum_xG_R(x)^2} ,$$

where $G_R$ is the two-point function at the length $R$. The sum is called the bubble. The formula also holds for $g=\infty$, where the first term in the denominator is zero. If the bubble is much larger than $R^\varepsilon$, then the coupling is small.

The second reason is that the bubble grows. If the model is nearly critical at the length $R$, then the correlations in smaller cubes cannot be small. The paper proves this with a version for long-range interactions of an inequality of [Simon 1980](https://doi.org/10.1007/BF01982711) and [Lieb 1980](https://doi.org/10.1007/BF01982712). It follows that each of many disjoint shells contributes a fixed amount to the bubble. So at an absolute length the coupling is as small as one likes, and then $\varepsilon$ is chosen so small that the factor $R^\varepsilon$ has not been felt.

The proofs represent the correlations of Ising spins by random currents. Quartic spins are limits of blocks of Ising spins, so they have the same inequalities.

## The first induction

From this length on one follows a few numbers: the coupling $g_R$, the *running mass* $y_R$, which is one for the free field, and the shape of the two-point function. The hypothesis of the induction says that at the length $R$

- the running mass is close to one, and the coupling is small,
- the fourth cumulant is a local vertex with the coupling $g_R$, up to an error of order $g_R^2$,
- the sixth cumulant is made of two such vertices joined by a line, up to an error of order $g_R^3$.

Why does this reproduce itself? In units of the length $R$, the errors which were made earlier shrink by a fixed factor when $R$ is multiplied by $e$. New errors appear, and their size is given by the present coupling. The coupling itself changes by the small fraction $\varepsilon+Cg_R$ only. So the errors have time to adapt to its present value. The hypothesis can fail in only one way: the running mass leaves the neighborhood of one. This is the subject of [Step 3](3-critical-mass.md).

## The number $\frac9{2\pi^2}$

The exact equation for the coupling is

$$\frac{R\partial_Rg_R}{g_R}=\varepsilon+4\rho_R-\sigma_R .$$

The number $\rho_R$ comes from fourth cumulants which are closed by a line, and $\sigma_R$ from sixth cumulants. By the hypothesis, the sixth cumulant is a sum over the ten ways to split six points into two triples. In four of them the new line closes a loop at one vertex, and to leading order these terms cancel with $4\rho_R$. The six others give the coefficient of $-g_R^2$.

To compute it one replaces the two-point function by that of the free field. There remains an integral over wave numbers. It is the integral of a derivative: a function which depends on how the interaction is cut off climbs from zero to one. Only the two end values matter, so the cutoff disappears from the result, and one gets $\frac9{2\pi^2}$ for $\varepsilon=0$.

## Where to read more

- Paper: Section 6 for the start, Section 7 for the induction (Theorem 7.8), Lemma 8.5 for the coefficient.
- Lean: [`Statements/S6`](../lean/Phi44Eps/Statements/S6), [`Statements/S7`](../lean/Phi44Eps/Statements/S7), [`Statements/S8`](../lean/Phi44Eps/Statements/S8).

---

[Overview](../README.md) · [← Step 1](1-signs.md) · [Step 3 →](3-critical-mass.md)
