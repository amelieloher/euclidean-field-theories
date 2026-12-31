# Step 6. The response to a wave

[Overview](../README.md) · [← Step 5](5-measure.md) · [Step 7 →](7-mobility.md)

**In the argument** a slow wave gets a nonlinear response of the size of the coupling. This is the second time that the operator is coarse-grained, and the main estimate of the second half of the paper.

## The question

Let $X$ be a wave of the field with the momentum $p$, normalized such that $\Vert\partial X\Vert=1$. Look at its response with the weight $e^{-t/R^2}$ at the time $t$. This leads to the equation

$$(\mathcal H+R^{-2})u=\mathcal A_R(p)\partial X ,$$

where $\mathcal A_R(p)$ is a number, chosen such that $u$ has the mean $\partial X$. The number has a second description:

$$\mathcal A_R(p)=\min\big\lbrace\mathbb E\langle u,(\mathcal H+R^{-2})u\rangle\ :\ \mathbb E\lbrack u\rbrack=\partial X\big\rbrace .$$

It is the least energy of a vector field with a given mean. This is the coefficient of the operator $\mathcal H$ at the length $R$. In infinite volume and for small $p$ it is

$$\mathcal A_R(p)=\frac1{\eta(R)R^2}+\nu(R)\vert p\vert^2+\dots ,$$

and this *defines* the mobility $\eta(R)$ and the stiffness $\nu(R)$ at the length $R$.

The solution is the gradient of a function $Z_R=\alpha_RX+W_R$ of the spins. The first part is a multiple of the wave. The second part $W_R$ is orthogonal to all linear functions of the spins. It is the nonlinear response, and it vanishes for a Gaussian field. The goal is

$$\Vert W_R\Vert\leq Cg_mR\qquad\text{for }\ell_m\leq R\leq\ell_{m+1} .$$

## What is hard

The spins at the length $R$ are influenced by all smaller scales. At these scales the coupling is larger. If one estimates their contributions one after the other, one loses a constant each time.

## What the paper does

**Two gradients.** A function of the field at one scale has two gradients at a larger scale. One can take the conditional expectation first and then differentiate. Or one can differentiate and then average over blocks. The two are different, even for a Gaussian field. But they are close when they are tested against the gradient of a slow function (Proposition 12.3). The proof uses the minimizers of [Step 1](1-observation.md).

**Move the equation to an observation.** With the two gradients one can move the equation from the spins to the observed field $\varphi_j$, where $j$ is a fixed number $k$ of steps before the scale of $R$. Up to a small part of the old size, the response of the spins is that of $\varphi_j$ to two sources: the nonlinear part of its own force, and the nonlinear part of the prediction of the wave from $\varphi_j$. The gradients of the contributions of much smaller scales have mean zero and are local. The observation averages them out, and this gains a power of $b^{-k}$.

**The induction closes.** If the bound holds at the earlier scales with a constant $D$, then it holds at the present scale with the constant

$$C_k+Cb^{-ck}D .$$

Choose $k$ first, such that the second factor is at most $\frac14$. Then choose $D$ large, and then $g$ small. For the first $2k$ scales a simple bound is enough. After them the constant $D$ reproduces itself through all scales.

## Where to read more

- Paper: Section 5 for the outline, Section 12 for the proof. The step is Theorem 12.9. Theorem 12.10 gives the bound for waves which are longer than $\ell_m$, and Section 13 extends it to all momenta.
- Lean: [`Statements/S12`](../lean/Phi44/Statements/S12).

---

[Overview](../README.md) · [← Step 5](5-measure.md) · [Step 7 →](7-mobility.md)
