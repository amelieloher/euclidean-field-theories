# Step 8. Bubbles

[Overview](../README.md) · [← Step 7](7-every-observable.md)

For three components there is one more difficulty in the second paper. It comes from the topology of the sphere.

![A bubble and its energy](../figures/bubble.svg)

*Left: a field in the plane which covers the sphere once. The color is the vertical component. Right: the energy of this field on the lattice, divided by* $\beta$. *It is always below* $4\pi$. *For a small bubble it is much smaller, and for large sizes it approaches this value.*

## What is hard

In [Step 7](7-every-observable.md) one deletes the rare parts of a configuration, and one bounds the change of a function $f_i$ by its gradient along a path. For this there must be a continuous path from the old configuration to the new one, without a large increase of the energy.

For $n=3$ the sphere has dimension two. Where neighboring spins are close, one can interpolate between them and obtain a continuous map from the plane to this sphere. Inside a small disk this map may cover the sphere once, like the field in the figure. No continuous path removes such a *bubble*, as long as the spins outside are fixed and neighbors stay close. The number of times by which the field covers the sphere can only jump, and at the jump there is a large angle. For $n\geq4$ the sphere has a larger dimension, and the field can slide off.

## The price of a bubble

[Belavin and Polyakov 1975](https://inspirehep.net/literature/107068) found the fields of least energy which cover the sphere once. Their energy is $4\pi$ times the stiffness, for every size and every position. So a bubble at the level $i$ has the small weight $e^{-4\pi b_i}$, up to a small error in the exponent.

But this is not small enough by itself. Compare two levels, $m$ steps apart. By [Step 2](2-coefficients.md) the stiffness changes by $\frac{\log L}{2\pi}$ in each step, for $n=3$. So to leading order the weight of a bubble grows by the factor

$$e^{4\pi\frac{m\log L}{2\pi}}=L^{2m} .$$

In the same steps the squared gradient grows by the same factor $L^{2m}$. In the comparison the two cancel to leading order. So this argument gives no decrease from level to level, and the contributions of the levels could not be summed.

## What the paper does

One more fact is used. A bubble can be at any place. If one looks at a bubble of the coarser level with the finer spins, then one can average over all $L^2$ positions inside a coarse square. This gains a factor $L^{-2}$ for the average of a square, up to a constant two. So the contribution of a level at the distance $m$ is at most of the order $(2L^{-2})^m$, up to corrections which grow much more slowly, and the sum converges if $L$ is large.

The energy $4\pi$ is known exactly, and the coefficient of the stiffness is known exactly. If one of them were only known up to a factor, then the argument would fail.

## Where to read more

- Second paper: Section 8. Section 2 has an overview.
- Lean: [`Statements/Del`](../lean/SigmaModel/Statements/Del), [`Statements/Join`](../lean/SigmaModel/Statements/Join).

---

[Overview](../README.md) · [← Step 7](7-every-observable.md)
