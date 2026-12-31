# Step 1. Observe the field

[Overview](../README.md) · [Step 2 →](2-every-field.md)

**In the argument** the field is averaged over blocks. Here is the precise version, and the formula on which the paper rests.

![One step for a single spin](../figures/one-step.svg)

*One step of coarse-graining for a single spin with the energy of a double well. Left: the old coefficient is negative near zero. The new one lies between two simple bounds. Right: the minimizer for the observation zero. Without the gradient term it would follow every variation of the coefficient; with it, the minimizer is an average.*

## What is hard

In the usual form of the renormalization group one integrates out the fluctuations of the field at small scales. What remains is a field at large scales, whose energy is complicated. To control this energy one expands it into many small pieces.

We want to keep the elliptic operator instead. For this we need a step which turns a Helffer–Sjöstrand operator into another one.

## What the paper does

**The observation.** The proof runs on a large torus. Let $T$ be the average over blocks of side $b$, multiplied by $b$, so that a critical field keeps its size. The first observation $\varphi_0$ is the field, slightly smoothed, plus a little noise. It is chosen such that the spins are independent if $\varphi_0$ is given. Then put

$$\varphi_{m+1}=T\varphi_m+\text{independent Gaussian noise of variance one} .$$

All fields live on the same probability space, and they form a Markov chain. No field is thrown away, and the same chain is used later for the dynamics.

**The new energy.** If $e^{-H_m}$ is the density of $\varphi_m$, then, up to an additive constant,

$$H_{m+1}(\varphi')=-\log\int\exp\big(-H_m(\varphi)-\tfrac12\vert T\varphi-\varphi'\vert^2\big)d\varphi .$$

The coefficient of the Helffer–Sjöstrand operator of $\varphi_m$ is the Hessian $H_m''$. So to follow the energies is to follow the coefficients of these operators.

**The formula.** Differentiate twice:

$$H_{m+1}''(\varphi')=1-\mathrm{cov}(T\varphi_m\ \vert\ \varphi_{m+1}=\varphi') .$$

The covariance is taken in the conditional law, and this law has its own Helffer–Sjöstrand operator $\partial^{\ast}\partial+H_m''+T^{\ast}T$. Insert the formula for covariances and complete the square. The result is

$$\langle h,H_{m+1}''(\varphi')h\rangle=\min_u\mathbb E\big\lbrack\vert\partial u\vert^2+\langle u,H_m''u\rangle+\vert Tu-h\vert^2\ \big\vert\ \varphi_{m+1}=\varphi'\big\rbrack .$$

The minimum runs over all functions $u(\varphi_m,x)$ of the old field and the site. So the new coefficient at the observed field $\varphi'$, in the direction $h$, is the least energy of the old operator among functions whose block average is close to $h$. In homogenization the coarse-grained matrix of a cube is the least energy among functions with a given slope on the boundary. The observation takes the place of the cube.

**Two bounds.** If one leaves out the term $\vert\partial u\vert^2$, then one can minimize separately at each field, and one gets a lower bound. It is the inequality of [Brascamp and Lieb](https://doi.org/10.1016/0022-1236(76)90004-5). If one takes $u$ independent of the field, one gets an upper bound. These two correspond to the harmonic and the arithmetic mean of a coefficient. They agree if the Hessian does not depend on the field, that is, for a Gaussian field.

**The minimizer.** The minimizer $u=\mathcal J_mh$ has a second use. The same random matrix moves gradients from one scale to the next. For a function $F$ of $\varphi_m$,

$$\partial_{m+1}\mathbb E\lbrack F\ \vert\ \varphi_{m+1}\rbrack=\mathbb E\lbrack\mathcal J_m^{\ast}\partial_mF\ \vert\ \varphi_{m+1}\rbrack ,$$

where $\partial_m$ is the gradient in $\varphi_m$.

The second half of the paper starts from this formula.

## Where to read more

- Paper: Section 2 for the formula, and Section 7.5 for the estimates of the minimizer.
- Lean: [`Statements/S7`](../lean/Phi44/Statements/S7) and [`Statements/S7b`](../lean/Phi44/Statements/S7b).

---

[Overview](../README.md) · [Step 2 →](2-every-field.md)
