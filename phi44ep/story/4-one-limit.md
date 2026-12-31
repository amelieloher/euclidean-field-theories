# Step 4. One limit

[Overview](../README.md) · [← Step 3](3-critical-mass.md) · [Step 5 →](5-two-lengths.md)

**In the argument** all deviations shrink except one. So two critical fields with different couplings become equal.

## What is hard

After Step 2 one knows a few numbers at the source zero. But the equation which moves the field from one length to the next uses the law at **every** source. Two laws whose first cumulants agree at the source zero could differ at large sources, and this difference could come back.

## What the paper does

Take two critical laws, with couplings $g$ and $g'$. In a finite box let $Z_R(h)$ and $Z_R'(h)$ be their partition functions at the length $R$ and the source $h$, and let $T_R=\log Z_R-\log Z_R'$. The difference of two solutions of a nonlinear equation solves a *linear* equation:

$$R\partial_RT_R=\frac{\alpha d_R}2\Big(\mathrm{tr}(K_R\partial^2T_R)+\langle\partial\log Z_R+\partial\log Z_R',K_R\partial T_R\rangle\Big) .$$

Here $\partial$ is the derivative in the source, $K_R=e^{R^2\Delta}$, and $d_R$ is the sum over $x$ of the kernel $D_R(x)$. This equation has a probabilistic meaning. Its solution is an average of the difference at a smaller length, along a random path of sources. The path is confined, because the covariances at every source are at most those at the source zero ([Step 1](1-signs.md)).

In units of the length, a derivative of order $n$ of $T_R$ is multiplied by about $(R/r)^{3-n(3-\alpha)/2}$ when one goes from the length $r$ to $R$. For $n\geq5$ and small $\varepsilon$ the exponent is negative, so these derivatives shrink. The paper proves this for the orders five to eight, which is enough, with a small loss in the exponent. Odd derivatives vanish at the source zero. What remains are the second and the fourth derivative at the source zero, that is, the two-point function and the fourth cumulant. By Steps 2 and 3 they are described by the mass, the coupling and the shapes of two kernels. The differences of the shapes shrink as well. The mass gives no freedom, because a difference in the mass would grow and leave the strip. So the whole difference of the two laws is controlled by the difference of the two couplings.

## The rate

For two couplings the leading terms of Theorem A suggest

$$R\partial_R(g_R-g_R')\approx(\varepsilon-2\beta g_{\ast})(g_R-g_R')=-\varepsilon(g_R-g_R') .$$

To make this rigorous one must bound also the difference of the two error terms by the difference of the couplings. The comparison of the two laws does this. So the difference decays at least like $R^{-\varepsilon}$, up to a correction of order $\varepsilon^2$ in the exponent. This is slow, but it goes to zero.

First one compares a critical law with itself at two different lengths. This shows that it converges. Then one compares two different couplings. This shows that there is one limit for all couplings, and for the Ising model.

## The scaling limit

The limit in Theorem C is the law of the field in which the interaction is cut off at the length at which one looks. To get the limit of the critical field itself (Theorem D), one removes the cutoff at a much larger length, and one shows that the field at the length $R$ does not notice this.

The number $\mathcal A(\varepsilon)=1-\frac{8\pi}{405}\varepsilon^2+\cdots$ comes from two vertices which are joined by three lines. To second order one can compute with the free field in the continuum at $\varepsilon=0$. There the cube of the two-point function is, away from the origin, a multiple of the kernel of the quadratic form. So the quadratic form is only multiplied by a number. That the power in the two-point function does not change is a consequence of the invariance of the limit under dilations.

## Where to read more

- Paper: Section 9 for the linear equation (Theorem 9.10), Section 10 for the fixed point, Section 11 for the scaling limit, Section 12 for the amplitude.
- Lean: [`Statements/S9`](../lean/Phi44Eps/Statements/S9), [`Statements/S10`](../lean/Phi44Eps/Statements/S10), [`Statements/S1112`](../lean/Phi44Eps/Statements/S1112).

---

[Overview](../README.md) · [← Step 3](3-critical-mass.md) · [Step 5 →](5-two-lengths.md)
