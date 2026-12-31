# Step 3. What shrinks

[Overview](../README.md) · [← Step 2](2-exact-step.md) · [Step 4 →](4-coefficients.md)

**In the argument** only the stiffness survives, because the dimension is four. This is a statement about the free field.

![The energy of a wave after several averages](../figures/marginal.svg)

*A free field which is averaged several times over blocks of side three. Left: the energy of a wave. After one average it has almost reached its limit. Right: the energy, divided by the square of the wave number. For long waves it tends to the stiffness, which is one after any number of averages.*

## The free field

Replace the group by its Lie algebra and the average by its linear part $T$. Then all laws are Gaussian, for fields up to gradients, and the step of [Step 2](2-exact-step.md) becomes a formula for quadratic forms,

$$\langle B,K_{m+1}B\rangle=\min_A\Big\lbrace\langle A,K_mA\rangle+\Vert B-TA\Vert^2\Big\rbrace ,\qquad K_0=\mathrm{curl}^{\ast}\mathrm{curl} .$$

These forms converge exponentially fast to a limit. The leading term for long waves does not change at all. In four dimensions the quadratic energy of a slowly varying field is, to leading order, the same at each length. So for the free field the stiffness is $\beta$ forever. The whole flow of the coupling is the correction to this statement.

## The best fine field

![The best fine field for a given average](../figures/spread.svg)

*Left: the average is concentrated at one place, and the curves show the best fine field after one, two and three steps, in the units of the coarse lattice. Right: its size and its curl. After* $j$ *steps they are of the orders* $b^{-j}$ *and* $b^{-2j}$.

The minimizer spreads the coarse field over the block. Since the average adds the $b$ links along a path, each fine link carries only a fraction of the order $1/b$, up to a gradient. One more factor is gained for the curl, since the minimizer is smooth.

Now take a term of the energy which is of degree $l$ in the curl. A fine field has $b^4$ times as many points as the coarse one. So after one step the term is multiplied by about

$$b^4\cdot b^{-2l}=b^{4-2l} .$$

For $l=2$ this is one. This is the stiffness, and it is *marginal*. For $l\geq3$ it is at most $b^{-2}$, and the term dies out. A quadratic term with two more derivatives also shrinks by $b^{-2}$.

This is the mechanism which closes the proof. In the theory of homogenization the error of a cube decreases because larger cubes see an average of many independent cubes. Here the errors decrease because the minimizer is small and smooth.

## Where to read more

- Paper: Section 3 for the free field, Section 6 for the proofs.
- Lean: [`M2/Statements/Linear.lean`](../lean/YMFlow/M2/Statements/Linear.lean).

---

[Overview](../README.md) · [← Step 2](2-exact-step.md) · [Step 4 →](4-coefficients.md)
