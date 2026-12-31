# Step 7. The exponent

[Overview](../README.md) · [← Step 6](6-worst-environment.md)

**In the argument** each factor $e$ of lengths multiplies the resistance by $1+\gamma_2\varepsilon^2$. Here is how one proves that the exponent exists, and how one computes it.

![The dynamic exponent](../figures/exponent.svg)

*Left: the integral for* $\gamma_2$. *Right: the growth of the resistance, to leading order.*

## The exponent exists

By [Step 6](6-worst-environment.md) the worst relaxation time $N_r$ and the average resistance are comparable at all lengths. Take a block of $K$ factors of $e$, from $r$ to $R=re^K$. The growth of $\log N$ over such a block can be read off, up to an error of order $\log K$, from the correlation in time of one diffusion. This diffusion moves the observation $h_r$, and it is determined by the laws of the field at the two lengths $r$ and $R$.

By Theorem C these laws converge, and the paper shows that the correlation converges with them. So all late blocks give the same number up to this error, and it does not depend on the coupling. Add up many blocks and divide by their total length. The error is at most a multiple of $\frac{\log K}K$. Then let $K$ tend to infinity. This gives the exponent $\gamma(\varepsilon)$. This is Theorem G, for the observation. In the last step one returns to the spins. This costs a constant which depends on $g$, but only once and not at every length.

## The value

Second order perturbation theory is correct over one block. Over many blocks the correction is no longer small. The paper proves two bounds for the mobility.

**The mobility is not too small.** Move a wave from long to short lengths with the Helffer–Sjöstrand formula. Write $X_v=\langle v,\varphi\rangle$. For two lengths $r\lt R$ which are not too far apart it says

$$\mathrm{cov}_{R,h}(X_v,F)=\mathbb E\big\lbrack\mathrm{cov}_{r,h_r}(X_{\mathcal Jv(h_r)},F)\ \big\vert\ h_R=h\big\rbrack ,$$

where $\mathcal Jv$ solves a Helffer–Sjöstrand equation whose coefficient is the covariance of the spins, given the source. If the coefficient did not fluctuate, then a constant wave would only be multiplied by a number. It does fluctuate, and the profile $\mathcal Jv(h_r)$ is random. Multiplied by the covariance, in units of the length, it is a martingale from one block to the next. In a block of $K$ factors of $e$ its second moment grows at most by the factor $1+\gamma_2K\varepsilon^2+O(\varepsilon^2)$. A martingale has no drift, so these factors can be multiplied over all blocks, and long blocks make the error small compared with the main term.

**The mobility is not too large.** The mobility is a least energy ([Step 5](5-two-lengths.md)). So every trial function gives a bound, and one does not need to know the minimizer. The trial function is built from the longest length to the shortest. In each block of $K$ factors of $e$ it gets a correction which is cubic in the field. This correction costs the fraction $\gamma_2K\varepsilon^2$ of the energy, and it gains twice as much.

## Where $\gamma_2$ comes from

As in [dimension four](../../phi44/story/7-mobility.md), the force on a slow wave is the cube of a nearly free field. The cube is made of three waves with the momenta $q_1+q_2+q_3=0$. They relax independently, at the rate $\vert q_1\vert^{3/2}+\vert q_2\vert^{3/2}+\vert q_3\vert^{3/2}$. The integral over all such triples, with the coupling at its limit $\frac{2\pi^2}9\varepsilon$, is

$$\gamma_2=\frac19\int_0^\infty\int_{\vert t_1-1\vert}^{t_1+1}\frac{t_2}{\sqrt{t_1}(1+t_1^{3/2}+t_2^{3/2})^2}dt_2dt_1=0.0463\ldots$$

Here $1$, $t_1$ and $t_2$ are the sides of the triangle formed by the three momenta.

## Where to read more

- Paper: Section 18 for the existence, Section 19 for the first bound, Section 20 for the second. Appendix A treats the heat-bath dynamics of the Ising model.
- Lean: [`Statements/S18A`](../lean/Phi44Eps/Statements/S18A), [`Statements/S19`](../lean/Phi44Eps/Statements/S19), [`Statements/S20`](../lean/Phi44Eps/Statements/S20).

---

[Overview](../README.md) · [← Step 6](6-worst-environment.md)
