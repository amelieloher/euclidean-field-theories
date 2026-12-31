# Step 4. The coarse-graining step

[Overview](../README.md) · [← Step 3](3-energy.md) · [Step 5 →](5-flow.md)

**In the argument** an attraction of range $\varepsilon$ and strength $v$ looks like one of range $r$ and strength $u_r$ if one looks from far away.

![The coarse-graining step](../figures/step.gif)

*The attraction in the blue disk is replaced by one on the orange ring, with a larger strength. The strength is chosen such that the minimizers agree outside the ring. The picture shows an attraction on a thin ring, for which the agreement is exact. In the paper the ring has a small width.*

## The statement

Fix a scale $R$, and let $r$ be between $2\varepsilon$ and $\frac R8$. Let $w_r$ be an attraction which lives near the circle of radius $r$ and has the integral $u_r$: one takes the uniform distribution on the circle and smooths it a little. By step 2 the minimizer $\chi$ has the value $u_R/u_r$ on the circle. It is harmonic near the circle, so the smoothing does not change its average, and

$$\int w_r\chi=u_R=\int w\chi .$$

Now take $R$ as the unit of length, draw two particles from the random density $m$ at this scale, and compare the two attractions,

$$\int f(y,z)\big(w(y-z)-w_r(y-z)\big)m(y)m(z)dydz .$$

For $f=1$ each of the two terms alone is of the order $u_R$. The paper proves that the difference is at most

$$Cu_Rr^\theta$$

in every moment, for some $\theta\gt0$, uniformly over all functions $f$ which are bounded by one and whose gradient is bounded by one plus the distances from the center. This also holds when more particles are present. The constants depend on the moment and on the number of particles. This is Proposition 5.13. It is the renormalization step.

It does not change the equation of the interface. No new interface with a coarser noise is constructed. What is replaced is the attraction between two particles which are drawn from the true density.

## Why it holds

Consider first two particles which only attract each other. Their density is a function $q$ of the center $y$ and of the relative position $z$. Divide it by the minimizer, $q=\chi U$. In homogenization this is the two-scale expansion: the corrector carries the oscillation, and the rest is smooth. Here $\chi$ carries the logarithm. The function $U$ solves

$$\partial_tU=\tfrac14\Delta_yU+\frac1{\chi^2}\nabla_z\cdot\big(\chi^2\nabla_zU\big) .$$

This equation has no term of order zero. Its coefficient $\chi^2$ varies slowly, by a relative amount of the order $u_R$ on each scale. So solutions are Hölder continuous, uniformly in $\varepsilon$.

Now insert $q=\chi U$ into the difference. If $fU$ did not depend on $z$, the difference would vanish by the choice of $w_r$. The difference only sees the oscillation of $fU$ over the distance $r$, and this is of the order $r^\theta$.

For the random density $m$ one also has to show that the difference is small in absolute value, and not only on average. This is done with second moments, that is, with two pairs of particles at the same time. The energy bound of [step 3](3-energy.md) controls the rest.

## Where to read more

- First paper: Section 4 for a sketch, Lemma 5.7 for the regularity, Proposition 5.13 for the step.
- Lean: [`Sec05/Contacts.lean`](../lean/KPZ/Statements/Sec05/Contacts.lean) and [`Sec05/Comparison.lean`](../lean/KPZ/Statements/Sec05/Comparison.lean).

---

[Overview](../README.md) · [← Step 3](3-energy.md) · [Step 5 →](5-flow.md)
