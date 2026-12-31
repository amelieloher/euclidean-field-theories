# Step 7. The mobility

[Overview](../README.md) · [← Step 6](6-response.md) · [Step 8 →](8-dynamics.md)

**In the argument** the nonlinear response undoes a part of the push. So the field moves more slowly, by an amount which one can compute.

## An exact equation

With the notation of [Step 6](6-response.md), the number $\alpha_R$ is the inverse of the mobility at the length $R$, for waves of momentum zero. It satisfies

$$R\frac{d\alpha_R}{dR}=\frac{2\Vert W_R\Vert^2}{R^2} .$$

So the inverse mobility only grows, and its growth at the length $R$ is given by the size of the nonlinear response. By Step 6 this is at most of order $g_m^2$, and the sum over the scales is finite. So the mobility has a limit $\eta_\infty$. The computation below shows that the growth is strictly positive, so that $\eta_\infty\lt1$ if $g$ is small.

## Where $\log(4/3)$ comes from

To leading order the force on a slow wave is the cube of the field. For the leading order one can compute as if the field were Gaussian, that is, a sum of independent waves, where the wave with momentum $p$ relaxes at the rate $\vert p\vert^2$. The cube, without its linear part, is made of three waves with momenta $p_1+p_2+p_3=0$, and it relaxes at the rate $\vert p_1\vert^2+\vert p_2\vert^2+\vert p_3\vert^2$. For small $g$ this gives

$$\frac{\Vert W_R\Vert^2}{R^2}\approx g_m^2I_0 ,\qquad I_0=\frac6{(4\pi)^4}\int_{\lbrack0,1\rbrack^3}\frac{dx_1dx_2dx_3}{(x_1+x_2+x_3)^2}=\frac{18\log(4/3)}{(4\pi)^4} .$$

The variables $x_1,x_2,x_3$ appear when one writes the three covariances and the response as integrals of exponentials. The integral over the cube is $3\log(4/3)$. At a fixed $g$ and as $R\to\infty$, the field already moves with the mobility $\eta_\infty$, and $I_0$ is replaced by $I_0/\eta_\infty$.

Now add up the later scales, as for the stiffness in [Step 3](3-one-step.md). The result is

$$1-\eta_\infty\alpha_R=1-\frac{\eta_\infty}{\eta(R)}\approx\frac{\log(4/3)}{8\pi^2}g_m\approx\frac{\log(4/3)}{9\log R} .$$

At a finite length the field is a little more mobile than in the limit, and a little less stiff. The product $\eta(R)\nu(R)$ is the diffusivity of the field. Its correction is $\frac{6\log(4/3)-1}{54\log R}$, and it is positive.

## What is hard

In Step 6 the coupling must be small depending on the number $k$ of steps by which one goes back. To get the exact constant one needs that $k$ tends to infinity, and then no fixed $g$ is small enough.

## What the paper does

The last section treats a fixed $g$. There one uses that the coupling $g_m$ tends to zero by itself as the scale grows. One needs a more precise version of the comparison of the two gradients: the first is close to $\eta_\infty^{-1}$ times the second, in the one place where it is needed. The proof uses a *corrector*, as in homogenization. It is the function $R^{-2}(\mathcal H+R^{-2})^{-1}1$ of the field and the site. Its mean is the mobility at the length $R$. A two-scale expansion brings the corrector into the formula, and an average at an intermediate scale replaces it by its mean.

## Where to read more

- Paper: Section 13.1 to 13.3 for the mobility at small coupling, Section 14 for the corrections at a fixed coupling. The statements are Theorem 13.11 and Theorem 14.1.
- Lean: [`Statements/S1314`](../lean/Phi44/Statements/S1314).

---

[Overview](../README.md) · [← Step 6](6-response.md) · [Step 8 →](8-dynamics.md)
