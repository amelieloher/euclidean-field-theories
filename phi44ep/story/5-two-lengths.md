# Step 5. Two lengths

[Overview](../README.md) · [← Step 4](4-one-limit.md) · [Step 6 →](6-worst-environment.md)

**In the argument** the field at larger lengths is a frozen environment. Here is the exact identity which replaces this picture. It is the basic step of coarse-graining in this paper.

![The identity between two lengths](../figures/two-scale.svg)

*The identity for a single Ising spin. Up to a small numerical error, orange is the sum of the three other curves. Left: at a short length the observation moves as fast as the rest, and the errors are not small. Right: at a long length it moves slowly.*

## What moves

If the coupling is large, then a single spin waits a long time before it changes its sign, and all constants would depend on $g$. So the paper does not move the spins. It moves the observation $\eta=h_{s_0}$ at a fixed length $s_0$ at which the coupling is already small. Its law has a density, and for this law there is a natural reversible diffusion with the generator

$$\mathcal L\psi=\mathrm{tr}(\Sigma\nabla^2\psi)-\langle\text{drift}(\eta),\nabla\psi\rangle .$$

The matrix $\Sigma$ is constant and close to the identity at large lengths. If one differentiates an equation for $\mathcal L$, one gets the Helffer–Sjöstrand equation for the gradient. Its zero order term contains the covariance of the spins, given the observation $\eta$. This is the random coefficient. In a free field a wave of length $R$ relaxes at a rate of order $R^{-\alpha}$. Here the mobility enters as well, and the question is how it changes with the length.

## The energy

Let $X_b$ be the observation tested with a profile $b$, that is, $\langle b,\eta\rangle$ up to a constant factor, which is chosen such that $\nabla X_b=b$. At the rate $\kappa$ one splits it into a slow part $U_b$ and a fast part $Y_b$:

$$U_b=\kappa(\kappa-\mathcal L)^{-1}(X_b-\mathbb EX_b) ,\qquad Y_b=X_b-\mathbb EX_b-U_b .$$

The *response* $\Gamma_\kappa\lbrack b\rbrack$ is the covariance of $X_b$ and $Y_b$. It is a least energy:

$$\kappa\Gamma_\kappa\lbrack b\rbrack=\min_\psi\mathbb E\Big\lbrack\langle b+\nabla\psi,\Sigma(b+\nabla\psi)\rangle+\kappa\psi^2\Big\rbrack .$$

In homogenization this is the energy of a corrector with the slope $b$. If $b$ is constant and has norm one, and without a source, its value is the mobility $1/a(\kappa)$ of the observation at the rate $\kappa$.

## From a short length to a long one

Let $\rho\lt R$. If one conditions on the observation $h_\rho$, then the remaining field has a law of the same kind, with the interaction cut off at $\rho$ and with a source. So it has a diffusion of its own, and a response of its own, which depends on $h_\rho$. This is the coefficient in the environment $h_\rho$.

Take the flux $J_b=\Sigma\nabla U_b$ at the length $R$, and average it, given $h_\rho$. If $h_\rho$ did not move, then the average would be the response in the environment $h_\rho$. The exact statement is the following. For every vector $v=v(h_\rho)$,

$$\mathbb E\lbrack\langle v,J_b\rangle\rbrack=\kappa\mathbb E\lbrack\Gamma^{\rho,h_\rho}_\kappa\lbrack v,b\rbrack\rbrack+I_{\mathrm{mob}}-I_{\mathrm{noise}} ,$$

where $\Gamma\lbrack v,b\rbrack$ is the bilinear form which belongs to $\Gamma\lbrack b\rbrack$.

The first error comes from the small difference of the matrices $\Sigma$ at the two lengths. The second one is the price for the motion of $h_\rho$. It has an explicit form, because the observation is the field plus Gaussian noise, and one can integrate by parts in the noise. If $\rho$ is much larger than the length which relaxes at the rate $\kappa$, then both are small, at the rates which the induction uses.

In homogenization a cube is divided into smaller cubes, and one pays for the boundary layers. Here lengths are nested by conditioning, there are no boundaries, and one pays for the motion.

## Where to read more

- Paper: Section 16. The identity is Proposition 16.4. Section 15 constructs the critical dynamics (Theorem F).
- Lean: [`Statements/S16`](../lean/Phi44Eps/Statements/S16), [`Statements/S15`](../lean/Phi44Eps/Statements/S15).

---

[Overview](../README.md) · [← Step 4](4-one-limit.md) · [Step 6 →](6-worst-environment.md)
