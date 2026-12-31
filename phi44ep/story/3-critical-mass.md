# Step 3. The critical mass

[Overview](../README.md) · [← Step 2](2-coupling.md) · [Step 4 →](4-one-limit.md)

**In the argument** exactly one mass stays balanced at all lengths. One finds it by shooting.

![Shooting for the critical mass](../figures/shooting.gif)

*The running mass as a function of the length, for the leading terms of its equation with* $\varepsilon=0.1$. *Each curve is one value of the running mass at the start. Curves which start too high leave the gray strip through the top, and curves which start too low leave it through the bottom. Each further correct digit of the starting value multiplies the length at which the strip is left by about the same factor. The black curve never leaves. A larger mass* $\lambda$ *of the model gives a smaller running mass.*

## The equation

As long as the coupling is small, the running mass $y_R$ satisfies

$$\frac{R\partial_Ry_R}{y_R}=\alpha(y_R-1)-\rho_R ,\qquad0\le\rho_R\le Cg_R .$$

Close to the balance, the deviation of $y_R$ grows like $R^\alpha$ to leading order, upwards or downwards.

## Shooting

By the induction of [Step 2](2-coupling.md) the description of the field is valid as long as $y_R$ stays in a narrow strip around one. If $y_R$ leaves the strip, then it does so with positive speed.

Look at an interval of masses $\lambda$. Those for which $y_R$ leaves through the top form an open set, because of the positive speed. The same is true for the bottom. Both sets are nonempty, and they are disjoint. An interval is not the union of two such sets, so there is a mass for which $y_R$ stays in the strip at all lengths. At this mass the susceptibility is infinite, and at every larger mass $y_R$ leaves through the bottom, where the susceptibility is finite. So it is the critical mass $\lambda_c$. It is unique: $y_R$ is monotone in $\lambda$, and in the strip the effect of a change of $\lambda$ grows at least like a multiple of $R$. So two different masses cannot both stay in the strip.

## What one learns

At the critical mass the description holds at all lengths. This gives Theorem A. For Theorem B one compares the critical field with the free field. Divide both two-point functions by their sums. Their difference, tested with a smooth function at the length $R$, gains a factor $R^{-2}$ from the symmetry, while the unstable direction grows only like $R^\alpha$ with $\alpha\lt2$. So the difference is at most of the order of the coupling, plus an error from the start which decays.

Close to the critical mass one learns when the strip is left. For $\lambda=\lambda_c\pm t$ this happens at the length $t^{-\nu}$, up to a factor $t^{o(1)}$. From the leading term alone one would expect $\nu=\frac1\alpha$. But the change of $y_R$ with the mass is an insertion of $\varphi^2$, and such an insertion also meets the quartic vertex in a loop with two lines. There are a third as many pairings as for the coupling. To first order this changes the rate of growth to $\alpha-\frac3{2\pi^2}g_R$, and at the limit of the coupling this is $\alpha-\frac\varepsilon3$.

## Where to read more

- Paper: Section 8. The exponents are in Sections 13 and 14.
- Lean: [`Statements/S8`](../lean/Phi44Eps/Statements/S8), [`Statements/S1314`](../lean/Phi44Eps/Statements/S1314).

---

[Overview](../README.md) · [← Step 2](2-coupling.md) · [Step 4 →](4-one-limit.md)
