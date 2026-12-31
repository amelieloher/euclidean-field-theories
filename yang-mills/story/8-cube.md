# Step 8. The operator in a cube

[Overview](../README.md) · [← Step 7](7-correlation-length.md)

Theorems D and E describe the operator itself. They compare it with what one knows from homogenization.

## The coefficients at a typical field (Theorem D)

The flow of [Step 6](6-all-steps.md) describes the matrix $\mathrm{Hess}H_m$ near a flat field. What does it look like at a typical field?

Fix a cube whose side is at most a power of the stiffness. With high probability all plaquettes in and near the cube are small. The matrix of the free field joins pairs of links. For each pair, transport it from one link to the other along a shortest path, with the observed field. Then the matrix $\mathrm{Hess}H_m$ in the cube, divided by $\bar a_m$, is close to the transported matrix. The error is at most $C\bar a_m^{-1/2}\log\bar a_m$ in operator norm. So in a given cube the random coefficients are nearly deterministic.

One cannot replace the cube by the whole torus. The paper gives an example for the original field. If $\beta$ is fixed and the torus grows, then the probability tends to one that somewhere the field is so far from flat that the matrix is negative there.

## The energy in a cube (Theorem E)

In homogenization one compares two energies in a cube of side $R$: a Dirichlet energy $\nu(p)$, where a slope $p$ is prescribed on the boundary, and a dual energy $\nu^{\ast}(q)$, where a flux $q$ is prescribed. The number $\nu(p)+\nu^{\ast}(q)-p\cdot q$ is not negative. If $q$ is the flux which belongs to $p$, then this number measures how well the cube represents the whole space. The proof that it tends to zero is the heart of the theory.

Here the analogous question is the following. Move the mean of one plaquette with speed one, and use as little energy as possible. If the vector field may use all links of the torus, then the least energy is the inverse of a variance ([Step 7](7-correlation-length.md)). If it may only move the links in a cube of radius $R$, and may only depend on these links, then the energy is larger. Theorem E says that

$$cR^{-8}\le\frac{\text{energy in the cube}}{\text{energy on the whole torus}}-1\le CR^{-8}$$

for all integers $R\geq2$ up to a small power of the stiffness.

**The upper bound.** Construct a vector field in the cube, from the explicit solution for the free field. What one misses is a function of two momenta, which decays quickly as soon as one of them is larger than $1/R$. Each momentum has four components, so the region where both are smaller has the volume $R^{-8}$.

**The lower bound.** Take plaquettes in another cube of side about $R$, at a distance of order $R$. The paper forms a function of them, the square of a normalized sum. No vector field in the first cube can see it. Its variance is bounded, and its covariance with the plaquette, multiplied by the stiffness, is at least of the order $R^{-4}$. This enters squared.

So both bounds have the same exponent. This is a case in which the rate of the error is known exactly.

## Where to read more

- Paper: Section 13.
- Lean: `TheoremD` and `TheoremE` in [`M456/Statements`](../lean/YMFlow/M456/Statements).

---

[Overview](../README.md) · [← Step 7](7-correlation-length.md)
