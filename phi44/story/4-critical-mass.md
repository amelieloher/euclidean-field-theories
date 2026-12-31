# Step 4. The critical mass

[Overview](../README.md) · [← Step 3](3-one-step.md) · [Step 5 →](5-measure.md)

**In the argument** the mass must be tuned so that it stays small through all scales.

![Choosing the mass](../figures/mass.svg)

*The mass at successive scales, for many starting values. The recursion is a simplified one. Each trajectory leaves the gray region between the two walls, except one.*

## What is hard

Fix the last scale $\ell_n$, and a small positive mass which the field should have there. This prescribes a mass at every earlier scale. Let $r_m$ be the deviation from it at the scale $\ell_m$. At the next scale $r_m$ becomes about $b^2r_m$. This is the only quantity in the proof which grows. The method controls it as long as it is of the order $g_m^2$, and $g_m$ tends to zero, so the allowed region becomes smaller and smaller.

A second question is whether the value which one finds is the critical one. The critical point is defined in infinite volume, by the summability of the correlations, and the proof runs on a large torus.

## What the paper does

**Shooting.** Draw two walls at $\pm K'u_m^2$ with $u_m=(g^{-1}+m)^{-1}$, which is of the size of $g_m$ and does not depend on $\lambda$. If $r_m$ is on a wall at one scale, then the next step throws it outside the next walls. As long as it is inside, it is increasing in $\lambda$. So the values of $\lambda$ for which it stays inside up to the last scale form an interval, on which $r_n$ runs from one wall to the other. There is exactly one $\lambda$ with $r_n=0$.

**Above the critical mass** the paper stops at a scale at which the mass is a small positive number. There the field is close to a Gaussian field with this mass, so the correlations are summable, and their sum is known. By comparing different last scales one finds the susceptibility: as $\lambda$ decreases to $\lambda_c$,

$$\chi(\lambda)=(c_g+o(1))\frac{\vert\log(\lambda-\lambda_c)\vert^{1/3}}{\lambda-\lambda_c} .$$

The power $\frac13$ also comes from counting. Change $\lambda$ a little. In each step the change of the mass is multiplied by $b^2$, and, since it can meet a quartic vertex in a loop with two lines, also by $1-\frac13\cdot\frac{9\log b}{8\pi^2}g_m$. Over many scales the second factors give the cube root of the coupling. This asymptotics was proved before by [Bauerschmidt, Brydges and Slade](https://doi.org/10.1007/s10955-014-1060-5), also for $N$ components, with the power $\frac{N+2}{N+8}$.

**Below the critical mass** the paper stops at a scale at which $r_n$ is a large negative multiple of the coupling. Look at the curvature of the energy in the constant direction. Its mean is that of a square, so it is not negative. But it would be negative if the spatial average of $\varphi_n$ were small. So the mean absolute value of this average is at least of the order $\sqrt{g_n}$. The paper concludes that the field is magnetized.

**From the torus to the infinite lattice.** The pressure of the model in an external field is compared from above and from below with those at the two masses which were just described. Here the paper uses correlation inequalities, and not the operator. Uniqueness at the critical point follows from a criterion of [Gunaratnam, Panagiotis, Panis and Severo](https://doi.org/10.4171/JEMS/1647).

## Where to read more

- Paper: Section 8.3 and 8.4 for the shooting, Section 9 for the critical point. The main statements are Theorem 8.15 and Theorem 9.4.
- Lean: [`Statements/S8b`](../lean/Phi44/Statements/S8b) and [`Statements/S9`](../lean/Phi44/Statements/S9).

---

[Overview](../README.md) · [← Step 3](3-one-step.md) · [Step 5 →](5-measure.md)
