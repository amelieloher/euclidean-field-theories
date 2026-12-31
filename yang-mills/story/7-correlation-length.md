# Step 7. The correlation length

[Overview](../README.md) · [← Step 6](6-all-steps.md) · [Step 8 →](8-cube.md)

**In the argument** the averaged field at the length $R_e$ has correlations, so the original field has them too.

![The stiffness as a function of the length](../figures/running.svg)

*Left: simulations of small systems and the equation of Theorem B without its error. Right: the same equation over a long range.*

## The coupling from one plaquette

The energy of the averaged field is not something one can measure. But the variance of one plaquette is. By the formula of the Helffer–Sjöstrand operator, the inverse of this variance is also a least energy,

$$\frac1{\mathrm{var}\lbrack\rho(U_m(p))\rbrack}=\min_{\mathsf X}\Big\lbrace\langle\mathsf X,\mathcal H_m\mathsf X\rangle\ :\ \mathbb E\lbrack\partial_{\mathsf X}\rho(U_m(p))\rbrack=1\Big\rbrace .$$

It is the least energy which is needed to move the mean of the plaquette with speed one. For the free field with the stiffness $\beta$ it is a constant times $\beta^2$, to leading order. So its square root, divided by the square root of this constant, is an inverse coupling. The paper adds two small corrections, which remove the effects of the first steps, and calls the result $1/g_m$. Theorem C says that it follows the flow.

To prove this one expands the expectation of a smooth local function of $U_m$. In a very large volume one cannot do this directly. The paper conditions on the field a number of steps later. The conditional expectation is close to a polynomial in the later field, and the part of the polynomial which is not constant decays exponentially in the number of steps.

## The last step

Let $m=M$ be the last step, with $b^M$ of the order of $R_e$. Take a plaquette of $U_M$ in the plane of the first two directions, and shift it by $R$ blocks in the fourth direction, with a large but fixed $R$. The covariance of the two is close to that of the free field, which is of the order $\bar a_M^{-2}R^{-8}$. So it is larger than a positive number which does not depend on $\beta$.

Given the original field $U_0$, the two plaquettes are independent, because they are averages over different blocks with independent noise. So their conditional expectations, given $U_0$, have the same covariance. These are two gauge invariant functions of the original field, which live in two cubes. The centers of the cubes are at the distance $Rb^M$, and the cubes themselves at least at half of this distance.

The tori become larger and larger, and the two functions may depend on the torus. The paper shows that the densities of the laws of finitely many links converge uniformly along the tori, so that the bound passes to the infinite volume.

Now use reflection positivity a second time. In infinite volume the correlations at a distance $d$ are given by the powers of a positive operator, the *transfer operator*, and they are at most $e^{-d/\xi}$ times the variances. So

$$c\le e^{-\frac{Rb^M}{2\xi}} ,$$

and the correlation length $\xi$ is at least a constant times $b^M$, that is, a constant times $R_e$. This is Theorem A.

The argument does not give an upper bound for $\xi$. For this one would need to know what happens at larger lengths, where one expects that the coupling is not small.

## Where to read more

- Paper: Section 12 for local functions, Section 5 for the proofs of the theorems.
- Lean: [`Statements/TheoremA.lean`](../lean/YMFlow/Statements/TheoremA.lean).

---

[Overview](../README.md) · [← Step 6](6-all-steps.md) · [Step 8 →](8-cube.md)
