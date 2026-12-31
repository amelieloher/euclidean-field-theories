# Step 1. The operator

[Overview](../README.md) · [Step 2 →](2-two-particles.md)

**In the argument** the noise is measured by counting pairs of particles. Here is where the particles come from.

![The height and the density](../figures/density.gif)

*A simulation. Left: a height, with a circle of radius* $\sqrt{2s}$. *Right: the derivative of the smoothed height at the center with respect to the height at each point, for growing smoothing times* $s$. *The colors show its square root, relative to the maximum in each picture. The derivative is a random probability density. Without the quadratic term it would be the heat kernel.*

## What is hard

We want to know how much noise the interface has at the scale $R$. In a linear equation one can follow the noise through the heat kernel. Here the equation is nonlinear, and the response of the interface to the noise depends on the interface.

## The equation

Take a smooth function $\Phi$ of the height, for example a function of finitely many Fourier coefficients, and let $G_t(h)=\mathbb E\lbrack\Phi(H_t)\vert H_0=h\rbrack$. This function solves $\partial_tG=\mathcal LG$, where $\mathcal L$ is the generator of the growing interface. Differentiate with respect to the height at the point $y$. The noise does not depend on the height, so its part commutes with the derivative. The other part gives new terms, and the derivative $n_t(h,y)$ solves

$$\partial_tn=\mathcal Ln+\tfrac12\Delta_yn-\nabla_y\cdot(n\nabla h) .$$

This is the Helffer–Sjöstrand equation of the interface. The variable $h$ is the environment, and it evolves by $\mathcal L$. The variable $y$ is the position of a particle which is carried by $\nabla h$. For equilibrium measures one obtains an equation of the same form, with a reversible dynamics. The growing interface is not reversible, but the computation does not need this.

If $\Phi$ is the height at one point, then $n$ is a point mass at the time zero and a probability density afterwards. The reason is that the equation preserves the order of two heights, and that it commutes with adding a constant.

The equation is useful because variances are energies,

$$\mathrm{Var}\lbrack\Phi(H_t)\vert H_0\rbrack=\int_0^t\mathbb E\Big\lbrack\iint w(y-z)n_s(y)n_s(z)dydz\ \Big\vert\ H_0\Big\rbrack ds .$$

Here $n_s$ is evaluated at the height $H_{t-s}$. This formula also holds for the smoothed height at a point. If $n_s$ is a probability density, then the double integral is about $v/\varepsilon^2$ times the probability that two particles, drawn from this density, are closer than $\varepsilon$.

## Removing the drift

The drift $\nabla h$ is very rough. In homogenization one would now coarse-grain it. The paper does something else. It uses a special function, the smoothed height

$$F_s(H,x)=\log\int p_s(x-y)e^{H(y)}dy ,$$

where $p_s$ is the heat kernel. This is the height after one has run the equation for the time $s$ without noise. Its derivative is explicit,

$$m_s(y)=\frac{p_s(y)e^{H(y)}}{\int p_s(z)e^{H(z)}dz} .$$

Now $\nabla m_s=m_s(\nabla\log p_s+\nabla H)$. So wherever $\nabla H$ appears in the equation, one can replace it by the explicit drift $\nabla\log p_s$, and a derivative of $m_s$. The rough coefficient disappears, by an identity.

What is the price? Let the interface evolve, and let the smoothing time decrease at the same rate. The equation for the density then has one more term, which contains the noise. When one looks at two particles, drawn independently from the density, and averages over the noise, then the main part of the equation for the relative position $z$ is

$$\Delta_z+w(z) .$$

There are also the explicit drifts, and terms with more particles, which keep the total mass equal to one ([Step 5](5-flow.md)). The noise acts as an attraction. This is what remains of the random medium, and it is what will be coarse-grained.

## Where to read more

- First paper: Section 2.
- Lean: [`Sec05/HelfferSjostrand.lean`](../lean/KPZ/Statements/Sec05/HelfferSjostrand.lean) for the equation, [`Sec05/Value.lean`](../lean/KPZ/Statements/Sec05/Value.lean) for several particles.

---

[Overview](../README.md) · [Step 2 →](2-two-particles.md)
