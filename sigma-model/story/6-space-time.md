# Step 6. Space and time

[Overview](../README.md) · [← Step 5](5-mass.md) · [Step 7 →](7-every-observable.md)

**In the argument** the length $r$ and the time $r^2/\beta$ belong together.

![The dynamics at three lengths](../figures/turning.gif)

*One spin and two averages, at the same times.*

## One formula for space and time

Take two spins at the distance $r$, at the same time. Or take one spin, now and after the time $r^2/\beta$. In both cases the correlation is

$$\Big(\frac{B(r)}\beta\Big)^{\frac{n-1}{n-2}}\Big(1+O\big(B(r)^{-1}\big)\Big) .$$

This is Theorem F. The reason is that both pairs share the average over a square of side $r$, and not much more.

The proof begins with the time $r^2/\beta$, and with two spins at a distance of at most $r$. Let $F$ be the difference between a spin and its prediction from the observed spins at the length $r$. The cost of rotations bounds the pairing of $F$ with all slow functions, so it bounds what is left of $F$ after the time $r^2/\beta$. What is left is small compared with the leading term.

Then one goes back to the time zero, for two spins at the distance $r$. The derivative of their correlation in time is minus a pairing of two gradients, which evolve by $\mathcal H$. Could something happen earlier than the time $r^2/\beta$? Only the interaction between neighbors moves a gradient from one site to the next. So a gradient spreads like a diffusion, and before the time $r^2/\beta$ almost nothing arrives.

## The limit of the field

Look at the spins in a region of size $r$, with $r$ large but much smaller than $r_\beta$. Take a smooth average of the spins over this region at the time zero. Its direction $E$ is a random point on the sphere. Subtract this one average from the spins at all times, multiply the difference by $\sqrt{\beta/\theta(r)}$, where $\theta(r)$ is the mobility, and measure the time in units of $r^2/\beta$. As $r$ and $B(r)$ tend to infinity, the result converges in law, as a random distribution, to a solution of the linear stochastic heat equation

$$\partial_tZ=\Delta Z+\sqrt2\xi$$

with a white noise $\xi$ in the tangent plane at $E$. This is Theorem G.

In homogenization one proves in this way that a diffusion in a random medium converges to a Brownian motion. Take a smooth average of the spins over a square of side $r$, with a small correction. The growth of its quadratic variation is twice the square of its gradient. By [Step 4](4-mobility.md) this is close to a constant times the projection onto the tangent plane at $E$. The constant contains the mobility, and this is why the mobility appears in the normalization.

## Slow observables

Take two separated squares whose side is a small fixed fraction of $r_\beta$, and a smooth function of the distance between their mean directions. Its variance is at least a positive constant. Its squared gradient is at most of the order $\beta/r_\beta^2$ in the mean. So this observable needs at least a time of the order $r_\beta^2/\beta$ to relax, and it is invariant under rotations of the whole system. This is Theorem E.

## Where to read more

- First paper: Sections 17 to 19, with an overview in Section 3.
- Lean: [`Statements/Point`](../lean/SigmaModel/Statements/Point), [`Statements/Field`](../lean/SigmaModel/Statements/Field), [`Statements/FieldLimit`](../lean/SigmaModel/Statements/FieldLimit).

---

[Overview](../README.md) · [← Step 5](5-mass.md) · [Step 7 →](7-every-observable.md)
