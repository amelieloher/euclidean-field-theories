# Step 8. The dynamics

[Overview](../README.md) · [← Step 7](7-mobility.md)

**In the argument** the nonlinear responses become small at large scales, so the dynamics becomes linear. This gives Theorems D and E.

## Theorem D: the scaling limit of the dynamics

**What is hard.** Test the field against a smooth function at the scale $R$. This gives a process $X(t)$. We want to show that it converges to the solution of a linear equation. But the cubic force $g\varphi^3$ on $X$ is not small, and it fluctuates quickly.

**What the paper does.** It writes the test function $h$ as a sum of waves of lengths comparable to $R$, and it replaces each wave $X$ of the field by the slow function $X+W/\alpha$ of [Step 6](6-response.md). Let $Z$ be the sum. It is close to the field tested with $h$, because the relative size of $W$ is the coupling at the scale $R$. And the generator of the dynamics maps $Z$ to the field tested with $\eta_\infty\nu_\infty\Delta h$, up to small terms. The fast part of the force is gone, because $Z$ has been built with the operator $\mathcal H$ in such a way that it absorbs this part. In homogenization one uses correctors in the same way.

What remains is a martingale. Its quadratic variation is close to an average over space of a local function of the field. Such an average is close to its mean, because distant parts of the field are nearly independent. The mean is $2\eta_\infty\Vert h\Vert^2$ per unit of time. So in the limit one obtains the linear equation

$$\partial_t\Phi=\eta_\infty\nu_\infty\Delta\Phi+\sqrt{2\eta_\infty}\xi .$$

## Theorem E: nearly Gaussian integration by parts

For a centered Gaussian field with the covariance $C$ one can integrate by parts: $\mathbb E\lbrack\varphi(x)F\rbrack=\sum_yC(x,y)\mathbb E\lbrack\partial_yF\rbrack$. Therefore the mean gradient of a function $F$ of the spins is the gradient of the linear part of $F$.

For the critical field the paper proves the inequality

$$\Vert\mathbb E\lbrack\partial F\rbrack-\partial\Pi F\Vert^2\leq\Big(\frac1{\eta_\infty}-1\Big)\Vert\partial F-\mathbb E\lbrack\partial F\rbrack\Vert^2 ,$$

where $\Pi$ is the projection onto linear functions of the spins. The constant is the best one. It is of the order of $g$. There is a better bound for a function $F$ which has no linear part and which is slow, in a sense made precise in the paper, at the length $R$:

$$R\Vert\mathbb E\lbrack\partial F\rbrack\Vert\leq\frac C{g^{-1}+\log R}\Vert F\Vert .$$

Here the coupling at the length $R$ takes the place of $g$.

One consequence is a formula for the mobility which does not mention time. The number $\eta_\infty$ is the infimum of $\Vert\partial F\Vert^2/\Vert\partial\Pi F\Vert^2$ over all functions $F$ with $\partial\Pi F\neq0$. So the mobility of the dynamics is a property of the equilibrium law. In homogenization there is a similar inequality: the energy of any function is at least the energy of its large-scale part, computed with the coarse-grained matrix.

## Where to read more

- Paper: Section 6 for the outline and Section 13.4 to 13.5 for the proofs.
- Lean: the theorems are stated in [`Statements/P1b`](../lean/Phi44/Statements/P1b).

---

[Overview](../README.md) · [← Step 7](7-mobility.md)
