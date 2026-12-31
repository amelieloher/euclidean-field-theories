# Step 6. All steps at once

[Overview](../README.md) · [← Step 5](5-rough-places.md) · [Step 7 →](7-correlation-length.md)

**In the argument** the errors do not matter. Here is why they do not accumulate, over about $\beta$ steps.

## One step near a flat field

Take a coarse field $V$ which is nearly flat. Fix the gauge, and measure the fine field in units of $\beta_m^{-1/2}$. The leading part of its energy, given $V$, is quadratic. For the Gaussian law with this energy one can solve the Helffer–Sjöstrand equation explicitly, for the local functions which one needs. For the true law this solution is not exact. It leaves a *residual*, which is again a local function, and which is smaller by the factor $\beta_m^{-1/2+\varepsilon}$. This holds if one tests with local functions and cuts off large fields. Then one solves the equation for the residual, and so on. This gives an expansion of the expectations and covariances in [Step 2](2-exact-step.md) in powers of $\beta_m^{-1/2}$.

The point is that one never expands the integral over the whole torus, which would be impossible in a volume of this size. One only expands expectations of local functions.

The result has two parts. One is the formal expansion, which can be computed ([Step 4](4-coefficients.md)). The other is the *remainder*, the difference between the local description of the energy near flat fields and its expansion. To leading order it is carried from one step to the next by the minimizer of [Step 3](3-what-shrinks.md) and by the mean over the Gaussian fluctuations around it.

## The remainder shrinks

By Step 3 the terms of higher order in the curl shrink. The quadratic term of the form of Wilson's energy does not shrink. But this term is not an error: one adds it to the stiffness $\beta_{m+1}$. This is the definition of the flow.

The remainder is not a single term of a given order, so the proof needs some care. An average over the fluctuations also produces quadratic terms from terms of higher degree, for example from those of degree four. The paper first treats the third derivative of the remainder. Over a block of many steps its bound is at least halved, up to a smaller error. Then it treats the second derivative, which gains the factor $b^{-2j}$ over $j$ steps. So an error which is made at one step is damped in later steps, and the errors form a geometric series.

## The induction

One would expect an induction over the length: the description holds at the length $b^m$, so it holds at the length $b^{m+1}$. The paper does something else. The induction is on the **accuracy**, at all lengths together.

Suppose one knows, at every length, that the remainder and its first three derivatives are at most of the order $\beta_m^{-u}$, up to a factor $\beta_m^\varepsilon$ for every small $\varepsilon$. Then each step makes an error of the order $\beta_m^{-u-1/2}$ only. These errors are damped, so the remainder is at most of the order $\beta_m^{-u-1/2}$, again at every length. So the accuracy has improved by the factor $\beta_m^{-1/2}$. Start with $u=\frac12$, which follows from the properties of the construction, and repeat this as often as needed.

After a few rounds the change of the stiffness is known up to $C/\beta_m^2$. The coefficients at the step $m$ are not yet their limits, and this gives one more error, of at most $Ce^{-cm}$. In each step the stiffness decreases by an amount between two positive constants, so the sum of all these errors is bounded, and this is what [Step 4](4-coefficients.md) needs.

## The stiffness as a property of the law

The number $\beta_m$ belongs to the construction. The number $\bar a_m$ of Theorem B is defined by the law of $U_m$ alone, as a second moment of the matrix $\mathrm{Hess}H_m$ at the flat field. The two agree up to an error which is smaller than every power of $1/\beta_m$.

## Where to read more

- Paper: Section 4 for the induction, Section 9 for one step, Section 10 for the damping.
- Lean: `Energy` in [`M2/Statements/OneStep.lean`](../lean/YMFlow/M2/Statements/OneStep.lean).

---

[Overview](../README.md) · [← Step 5](5-rough-places.md) · [Step 7 →](7-correlation-length.md)
