# Step 2. Two particles

[Overview](../README.md) · [← Step 1](1-operator.md) · [Step 3 →](3-energy.md)

**In the argument** the returns of two particles form a geometric series. For two particles there is an exact computation. It gives the logarithm, the number $\frac1{2\pi}$ and the right number at the start.

![The minimization for two particles](../figures/two-particles.svg)

*Left: the function which minimizes the energy, as a function of the distance of the particles. Outside the range of the attraction it is a straight line in the logarithm of the distance. Right: the energy of functions between the constant one and the minimizer. The constant function gives* $-v$, *and the minimum is* $-u_R$.

## The problem

Let $z$ be the relative position, and let $v$ be small. Look at the disk of radius $R$, and assume that at the distance $R$ the density of pairs is one, as for free particles. What is the density inside, in equilibrium? It is the solution of

$$\Delta\chi+w\chi=0\quad\text{for }\vert z\vert\lt R ,\qquad\chi=1\quad\text{for }\vert z\vert=R .$$

As long as $R$ is not too large, there is a positive solution, and it also minimizes an energy,

$$-u_R=\min\Big\lbrace\int_{\vert z\vert\lt R}\big(\vert\nabla f\vert^2-wf^2\big)dz\ :\ f=1\text{ for }\vert z\vert=R\Big\rbrace ,\qquad u_R=\int w\chi .$$

In homogenization, the coarse-grained coefficient of a cube is the least energy of a function with given boundary values. Here $u_R$ is the *coarse-grained attraction*. It says how strong the attraction is for particles which come from the distance $R$.

## From one scale to the next

Outside the range $\varepsilon$ of the attraction, $\chi$ is harmonic and radial. In dimension two such a function is a logarithm, and the coefficient is given by the flux. So

$$\chi(z)=1+\frac{u_R}{2\pi}\log\frac R{\vert z\vert} .$$

Now compare the disks of radius $r$ and $R$. The two minimizers are multiples of each other in the smaller disk. This gives

$$\chi(z)=\frac{u_R}{u_r}\quad\text{for }\vert z\vert=r ,\qquad\frac1{u_r}=\frac1{u_R}+\frac1{2\pi}\log\frac Rr .$$

The second formula is the flow, and it is exact. In homogenization the energy of a large cube and those of its parts are related by an inequality. For two particles in dimension two there is an identity.

If one starts at $\varepsilon$, then $u_\varepsilon=v+O(v^2)$ and

$$\frac1{u_R}=\frac1{u_\varepsilon}-\frac1{2\pi}\log\frac R\varepsilon .$$

At the radius where the right side vanishes, the energy is no longer bounded from below. There the attraction is strong enough to bind two particles. Up to a constant factor this is the length $R_{\ast}$.

## What has to be proved

This is a problem for two particles. The interface knows nothing of it yet. The theorem says that the measured noise of the interface is $u_R$, up to a relative error of the order $u_R$. This is the subject of the next three steps.

## Where to read more

- First paper: Section 2, and Proposition 5.4.
- Lean: the folder [`DiskProblem`](../lean/KPZ/Proofs/DiskProblem).

---

[Overview](../README.md) · [← Step 1](1-operator.md) · [Step 3 →](3-energy.md)
