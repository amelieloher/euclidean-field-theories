# Step 3. One step

[Overview](../README.md) · [← Step 2](2-every-field.md) · [Step 4 →](4-critical-mass.md)

**In the argument** two vertices are joined by two or by three lines. This page does the computation, and says how the error is controlled.

## The computation

Write the interaction as $V=\frac g4\sum_x\varphi(x)^4$, corrected by the terms which make it orthogonal to quadratic functions of the field. For a small $g$ the new energy is

$$H'=\text{Gaussian part}+\mathbb E_0\lbrack V\rbrack-\tfrac12\mathrm{var}_0(V)+\dots$$

The expectation $\mathbb E_0$ is over the fluctuations which the observation does not see. In this computation we pretend that they live exactly at distances between $\ell$ and $b\ell$, and we take the stiffness one. There the Green function is close to $\frac1{4\pi^2\vert x\vert^2}$. In the paper there is no such cutoff, and differences of covariances at consecutive scales take its place.

**Two lines.** In $\mathrm{var}_0(V)$ there are two vertices $\frac g4\varphi(x)^4$ and $\frac g4\varphi(y)^4$. Join them by two lines. There are $6\cdot6\cdot2=72$ ways, and $\varphi(x)^2\varphi(y)^2$ remains. The field varies slowly, so this is close to $\varphi(x)^4$. Compare with $\frac{g'}4\varphi^4$:

$$g'\approx g-9g^2\sum_{\ell\leq\vert x\vert\lt b\ell}G_0(x)^2 ,\qquad\sum_{\ell\leq\vert x\vert\lt b\ell}G_0(x)^2\approx\int_\ell^{b\ell}\frac{2\pi^2r^3dr}{(4\pi^2r^2)^2}=\frac{\log b}{8\pi^2} .$$

The integrand is $1/r$. Every scale contributes the same amount, and this happens only in dimension four.

**Three lines.** Join the vertices by three lines. There are $4\cdot4\cdot6=96$ ways, and $\varphi(x)\varphi(y)$ remains. Write it as $\frac12\varphi(x)^2+\frac12\varphi(y)^2-\frac12(\varphi(x)-\varphi(y))^2$. The first two terms change the mass. The last one is a gradient, and it raises the stiffness:

$$\nu'\approx\nu\Big(1+3g^2\sum_{\ell\leq\vert x\vert\lt b\ell}x_1^2G_0(x)^3\Big) ,\qquad\sum_{\ell\leq\vert x\vert\lt b\ell}x_1^2G_0(x)^3\approx\frac14\int_\ell^{b\ell}\frac{r^2\cdot2\pi^2r^3dr}{(4\pi^2r^2)^3}=\frac{\log b}{128\pi^4} .$$

**The number 54.** At the scale $\ell_m$ all later increments of the stiffness are missing. Relative to $\nu_\infty$ they add up to

$$\frac{3\log b}{128\pi^4}\sum_{i\geq m}g_i^2\approx\frac{3\log b}{128\pi^4}\cdot\frac{8\pi^2}{9\log b}g_m=\frac{g_m}{48\pi^2}\approx\frac1{48\pi^2}\cdot\frac{8\pi^2}{9\log\ell_m}=\frac1{54\log\ell_m} .$$

The initial coupling has disappeared from the result.

## What is hard

The energy is not of the simple form with three parameters. There is a remainder, which contains everything else. If each step added a new remainder to the old one, then the sum would soon be larger than the terms which we follow.

## What the paper does

**One interpolation.** The paper connects the Gaussian law with the true conditional law by one path of laws, and expands to second order along it. By [Step 2](2-every-field.md) all laws on this path have convex energies. So their covariances and cumulants are bounded with the Helffer–Sjöstrand operator, and the error is a cumulant of three factors of size $g_m$.

**The remainder is renewed.** One step contracts the old remainder by a small factor and adds a new one of size at most $Cg_m^2$. The constant $C$ does not depend on how large the old remainder was allowed to be. Therefore a bound $K'g_m^2$ with a large $K'$ reproduces itself.

**The coefficients on the lattice.** At the first scales the lattice is still visible, and the coefficients differ from their limits. This difference decays like a power of the scale and does not change the limits.

## Where to read more

- Paper: Section 8.1 and 8.2. The step is Theorem 8.10, and the coefficients are computed in Proposition 8.12.
- Lean: [`Statements/S8a`](../lean/Phi44/Statements/S8a).

---

[Overview](../README.md) · [← Step 2](2-every-field.md) · [Step 4 →](4-critical-mass.md)
