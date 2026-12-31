# Step 4. The two coefficients

[Overview](../README.md) · [← Step 3](3-what-shrinks.md) · [Step 5 →](5-rough-places.md)

**In the argument** the fluctuations have a charge and a spin, and the spin wins.

![Energy levels](../figures/landau.svg)

*The first coefficient in the continuum.*

## The first coefficient

Put the system in a uniform field of small strength $t$, in one direction of the Lie algebra. For small $t$ the energy per point is close to $\frac{\bar a}2t^2$, so one can read the stiffness from it. The fluctuations around the uniform field change this energy.

The components of the fluctuations which do not commute with the uniform field see it as a magnetic field. A particle of charge one in a magnetic field has the energy levels $(2n+1)t$ for its motion across the field. This makes the uniform field a little stiffer. The contribution to the decrease of the stiffness is $-\frac13$. The fluctuations are vectors, so they also have a spin. Two of the components have the levels $(2n+1)t\pm2t$. They make it less stiff, and the contribution is $4$. The sum is

$$4-\frac13=\frac{11}3 ,$$

and after counting the components of the Lie algebra one gets $\kappa=\frac{11N^2}{12\pi^2}$.

This is the calculation in the continuum. In the paper the fluctuations are those of one average over blocks on the lattice. They give a quotient of two determinants, one for the fine field and one for the coarse field. Take the logarithms and look at the terms of second order in $t$. If one cuts both off at the same distance $R$, then they contribute $-\kappa\log R$ and $-\kappa\log(R/b)$, since the two lattice spacings differ by the factor $b$. The difference is exactly $-\kappa\log b$. The details of the average do not matter in the limit of many steps.

## The second coefficient

The next order comes from graphs with two loops. One sums over the positions of their vertices, with a cutoff at the distance $R$ between them, and asks how the sum changes with $\log R$. For vertices which are much closer than $R$, gauge invariance makes the contributions to this change cancel. Only pairs of vertices at a distance comparable to $R$ remain. For large $R$ the lattice may be replaced there by the continuum.

![The second coefficient](../figures/universal.svg)

*The cutoff for the distance of two vertices falls from one to zero between* $R$ *and* $2R$. *The three curves belong to three ways to do this. The contributions of each distance are different, but the integral is always* $-\frac{17}{12}$.

What remains is one explicit integral over a shell of distances. It contains the cutoff only through its derivatives, and after an integration by parts the cutoff disappears. Together with the factors from the angles and from the group, the number $-\frac{17}{12}$ gives $-\frac{51}{121}\kappa^2$ for each factor $e$ of the length. The integrand itself is a sum over seven graphs. The table of their contributions is computed by a short [program](../paper/two-loop-table.py), and in Lean it is proved.

## Why both are needed

Let $y$ be the stiffness. Put $\Phi(y)=y-\frac{51}{121}\kappa\log y$. By Theorem B the number $\Phi$ decreases by $\kappa\log b$ in every step, with errors that can be summed. So the stiffness is of order one when

$$b^m\approx e^{\Phi(\beta)/\kappa}=\beta^{-\frac{51}{121}}e^{\beta/\kappa} .$$

Without the second coefficient the errors would add up to $\log\beta$, and the power of $\beta$ would be unknown.

## Where to read more

- Paper: Section 3 for the plan, Section 8 for the expansion, Section 11 and Appendix B for the coefficients.
- Lean: [`M3/Statements/Slope.lean`](../lean/YMFlow/M3/Statements/Slope.lean).

---

[Overview](../README.md) · [← Step 3](3-what-shrinks.md) · [Step 5 →](5-rough-places.md)
