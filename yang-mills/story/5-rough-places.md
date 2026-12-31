# Step 5. Rough places

[Overview](../README.md) · [← Step 4](4-coefficients.md) · [Step 6 →](6-all-steps.md)

**In the argument** the field is nearly flat. This is true at most places, but it need not be true everywhere.

## What is hard

The torus must be larger than $R_e$, which is exponentially large in $\beta$. It is very unlikely that a given plaquette is far from one, but there are so many of them that one cannot exclude such places. At a rough place the energy cannot be expanded, and the matrix of the operator may be negative.

## What the paper does

**Large plaquettes are rare.** For Wilson's law one can use *reflection positivity*. If one reflects the lattice at a hyperplane, then the law has a certain positivity, and this gives the chessboard estimate of [Fröhlich, Israel, Lieb and Simon 1978](https://doi.org/10.1007/bf01940327). It bounds the probability of an event in one block by a root of the probability that the event, reflected again and again, happens in all blocks. The order of the root is the number of blocks. For a large plaquette this leads to a computation with the energy.

It is not known whether the averaged field $U_m$ has this positivity. The paper therefore applies the estimate to the original field $U_0$, and to conditional expectations of functions of $U_m$, given $U_0$. These are local functions of $U_0$, because the averages have a finite range. The result is

$$\mathbb P\big\lbrack\vert U_m(p)-1\vert\gt t\big\rbrack\le\beta_m^C\exp\big(-c\beta_m\min\lbrace t^2,\tau_mt\rbrace\big) ,$$

where $\tau_m$ is a small threshold, a little larger than $\beta_m^{-1/2}$. So plaquettes above this threshold are very unlikely. A typical plaquette has the size $\beta_m^{-1/2}$.

**From most fields to a given field.** From this the paper derives bounds for the difference between the energy $H_m$ and its local description near flat fields. In the mean over all fields, its derivatives are smaller than every power of $1/\beta_m$. But the expansion of one step is needed at every nearly flat coarse field, and not for most of them. The paper compares a given field with a small neighborhood of it. A nearly flat field in a cube of side $(\log\beta_m)^C$ has a neighborhood whose probability is not too small, at least $\exp(-(\log\beta_m)^{C'})$. The mean error is even smaller than this probability. So it is small also after one conditions on the neighborhood, and a bound for one more derivative carries this to the field itself.

This is the only place where large plaquettes are treated, and the only place inside the flow where the special form of Wilson's law is needed.

## Where to read more

- Paper: Section 7. The statement is Proposition 4.4.
- Lean: [`M1/Statements/Large.lean`](../lean/YMFlow/M1/Statements/Large.lean).

---

[Overview](../README.md) · [← Step 4](4-coefficients.md) · [Step 6 →](6-all-steps.md)
