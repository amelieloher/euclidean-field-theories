# Step 2. The exact step

[Overview](../README.md) · [← Step 1](1-blocks.md) · [Step 3 →](3-what-shrinks.md)

**In the argument** the energy of the average is a least energy, plus the effect of the fluctuations. Here is the exact version. It is the place where the Helffer–Sjöstrand operator is coarse-grained.

![One exact step for one link](../figures/step.svg)

*The formula of this page for a single link with the group SU(2). There is no average over a block here, only the noise. For a free field both terms would be constant, and their sum would be half of the old coefficient. For the group the sum depends on the observed value.*

## The formula

Let $V=U_{m+1}$ be the observed field, and let $\mathcal N(U,V)$ be the energy of the transition from the fine field $U$ to $V$, so that

$$e^{-H_{m+1}(V)}=\text{const}\int e^{-H_m(U)-\mathcal N(U,V)}dU .$$

Change $V$ a little in the direction $B$, and differentiate twice. The result is

$$\mathrm{Hess}H_{m+1}(V)(B,B)=\mathbb E_V\big\lbrack\mathrm{Hess}_V\mathcal N(B,B)\big\rbrack-\mathrm{var}_V\big\lbrack\partial_B\mathcal N\big\rbrack .$$

The expectation and the variance are taken in the law of $U$, given $V$. This law has its own Helffer–Sjöstrand operator $\mathcal H_V$. Let $\partial^{\ast}$ be the adjoint of the gradient in this law, so that $\mathbb E_V\lbrack F\partial^{\ast}\mathsf X\rbrack=\mathbb E_V\lbrack\langle\partial F,\mathsf X\rangle\rbrack$. A variance can be written with the inverse of the operator, or as a maximum over vector fields of finite energy,

$$\mathrm{var}_V\lbrack f\rbrack=\max_{\mathsf X}\Big\lbrace2\mathbb E_V\lbrack f\partial^{\ast}\mathsf X\rbrack-\langle\mathsf X,\mathcal H_V\mathsf X\rangle\Big\rbrace .$$

If one completes the square, one sees that the right side is at most the variance. It is equal to the variance for a gradient $\mathsf X$ with $\partial^{\ast}\mathsf X=f-\mathbb E_V\lbrack f\rbrack$, and such a gradient exists. Insert this above, with $-\mathsf X$ in the place of $\mathsf X$. Then

$$\mathrm{Hess}H_{m+1}(V)(B,B)=\mathbb E_V\big\lbrack\mathrm{Hess}_V\mathcal N(B,B)\big\rbrack+\min_{\mathsf X}\Big\lbrace\langle\mathsf X,\mathcal H_V\mathsf X\rangle+2\mathbb E_V\big\lbrack\partial_B\mathcal N\partial^{\ast}\mathsf X\big\rbrack\Big\rbrace .$$

The left side is the matrix of coefficients of the operator $\mathcal H_{m+1}$. The right side is a least energy of the operator at the finer scale, with a prescribed change $B$ of the coarse field. This is Proposition 2.3 of the paper. It is an identity, for every field $V$ and in every volume.

## The minimizer

The minimizer is a vector field $\mathcal J_VB$. It says how the fine field should move if the coarse field moves in the direction $B$. The paper calls it the *link* between the two scales. It has a second use: for every function $F$ of the fine field with a square integrable gradient,

$$\partial_B\mathbb E_V\lbrack F\rbrack=\mathbb E_V\big\lbrack\langle\partial F,\mathcal J_VB\rangle\big\rbrack .$$

So it turns a derivative with respect to the coarse field into derivatives with respect to the fine field. In homogenization the gradient of the corrector does the same. Over several steps one multiplies the links.

## What it gives, and what it does not

One inequality is easy. The minimum is at most zero, as one sees with $\mathsf X=0$. The first term is at most $\beta_m\Vert B\Vert^2$, by a direct computation with the noise. So the coefficients are bounded from above by $\beta_m$, at every field and in every volume.

There is no lower bound of this kind. Far from a flat field the matrix can be negative, as in the figure. For the original field, the probability that there is such a place somewhere tends to one as the torus grows. In homogenization one usually starts from coefficients which are positive everywhere. Here one must know where the field is, and the next steps are about this.

## Where to read more

- Paper: Section 2, Lemma 2.2 and Propositions 2.3 and 2.4.
- Lean: `ExactStep`, `Composed` and `HSBound` in [`M2/Statements/Linear.lean`](../lean/YMFlow/M2/Statements/Linear.lean).

---

[Overview](../README.md) · [← Step 1](1-blocks.md) · [Step 3 →](3-what-shrinks.md)
