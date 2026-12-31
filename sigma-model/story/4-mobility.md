# Step 4. The mobility

[Overview](../README.md) · [← Step 3](3-rotations.md) · [Step 5 →](5-mass.md)

**In the argument** the mobility is the squared speed of the average spin, divided by the cost of the rotation.

![The running quantities](../figures/flow.svg)

*The leading formula for the mobility is the quotient of the green curve by the orange one.*

## The cost cannot be smaller

[Step 3](3-rotations.md) gives an upper bound for the cost, from a trial two-form. For a lower bound one uses the dual problem, with a gradient as a trial function.

Let $y$ be a smooth version of the direction of the average spin in the square $Q$. If one turns all spins of $Q$, then $y$ turns as well. So the pairing of the rotation $U_A$ with the gradient $Dy$ is known, whatever the law of the spins is. What remains is the size of the gradient $Dy$. It is computed in the same way as the cost, in groups of steps. In each group the average becomes shorter, and this makes the derivative of the direction larger. The result is that the square of $Dy$ is, in the mean and to leading order, $\beta/B(r)$ divided by the area, times the projection onto the tangent plane.

The two bounds agree to leading order. So what is left of the rotation is known as well: it is close to a multiple of the gradient of the direction $y$, in the direction of the turn. The coarse-grained matrix is $B(r)/\beta$ times the projection onto the rotations which move the neighboring average spin.

## The length of the average spin

All $n-1$ directions of the fluctuations make the average shorter. For a small variance $v$ in each direction, the length is multiplied by $1-\frac{n-1}2v$. Over many steps the variance is on average $v=\frac{\log L}{2\pi b}$ in each step. With the change of $b$ from [Step 2](2-coefficients.md) this gives

$$\text{length}^2=\Big(\frac{B(r)}\beta\Big)^{\frac{n-1}{n-2}}\Big(1+O\big(B(r)^{-1}\big)\Big)$$

in mean square.

For a spherical harmonic of degree $l$ the exponent of the square is $\frac{l(l+n-2)}{n-2}$.

## The mobility

Let $X_p$ be a wave of the first component of the spins with momentum $p$, normalized such that $\Vert DX_p\Vert=1$. Its *response* at the length $r$ is defined by the operator,

$$M_r(p)=\frac{\beta}{r^2}\Big\langle DX_p,\Big(\mathcal H+\frac\beta{r^2}\Big)^{-1}DX_p\Big\rangle .$$

It is the least energy among functions close to $X_p$, and it also says how far the wave moves in a random time of mean $r^2/\beta$. The *mobility* $\eta_r(p)$ is the least energy if in addition the component along $X_p$ is fixed. If the wave is long, then it is moved by turning all spins, and the mobility is the squared speed divided by the cost. For a shorter wave one turns the spins by different amounts, and this costs more. The result is Theorem D. With $\theta(r)=(B(r)/\beta)^{\frac1{n-2}}$,

$$\frac{M_r(p)}{\theta(r)}=\frac1{1+r^2\omega(p)}+O\big(B(r)^{-1/3}\big)\qquad\text{and}\qquad\frac{\eta_r(0)}{\theta(r)}=1+O\big(B(r)^{-1/3}\big) ,$$

where $\omega(p)\approx\vert p\vert^2$ is the symbol of the lattice Laplacian. The dependence on $p$ is the same as in a free field. So the wave moves less, but its time scale is still $r^2/\beta$.

## Where to read more

- First paper: Sections 8, 9 and 13.
- Lean: [`Statements/Mob`](../lean/SigmaModel/Statements/Mob), [`Statements/Spin`](../lean/SigmaModel/Statements/Spin).

---

[Overview](../README.md) · [← Step 3](3-rotations.md) · [Step 5 →](5-mass.md)
