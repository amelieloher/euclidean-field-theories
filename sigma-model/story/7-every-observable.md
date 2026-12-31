# Step 7. Every observable

[Overview](../README.md) · [← Step 6](6-space-time.md) · [Step 8 →](8-bubbles.md)

**In the argument** nothing is slower than the slowest waves. This is the main theorem of the second paper.

## What is hard

The claim is an inequality for **every** function $f$ of the spins for which the right side makes sense, on tori whose side is at least of the order $r_\beta$ and in the plane:

$$\mathrm{Var}(f)\le C\frac{r_\beta^2}\beta\mathbb E\lbrack\vert Df\vert^2\rbrack .$$

The function $f$ may depend on all spins, and it may be concentrated on a very rare event. Decay of correlations does not give such a bound, and neither do estimates which hold with high probability.

## Follow the gradient

Observe the spins on larger and larger squares, as in [Step 1](1-observations.md). Let $f_i$ be the expected value of $f$, given the observed spins at the level $i$. As $i$ grows, $f_i$ depends on less and less, and the variance of $f$ is the sum of the variances which are lost in each step and of the one which remains at the end.

The loss in one step is a variance in the law of the finer spins, given the coarser ones. Where the finer spins are close to their predicted values, this law is strictly convex in good coordinates, so the loss is at most $\frac C{b_i}$ times the squared gradient $P_i$ of $f_i$. The other configurations are treated below, and they give one more term. So everything depends on how the gradient $P_i$ grows.

Here the Helffer–Sjöstrand formula enters again, now for the law of one step. If one moves a coarse spin, then the law of the finer spins changes. The formula writes the change of an expectation as an average of the gradient along a velocity field. In coordinates $z$ of the finer spins this velocity is

$$-\Big(\frac1b\partial_z^{\ast}\partial_z+W_{zz}\Big)^{-1}\partial_z\dot W .$$

Here $bW$ is the energy of the finer spins, and the dot is the derivative in the coarse spin. The coordinates move as well, and one adds their motion. This is the operator of the overview, for one step. Its zero order term $W_{zz}$ is bounded from below and local, so the inverse decays exponentially.

## One factor in each step

If a coarse spin moves with speed one, then all $L^2$ finer spins of its square move with it. So the squared gradient grows by $L^2$. This is only the first approximation. The curvature gives a correction,

$$P_{i+1}\le L^2\Big(1-\frac{(n-2)c_i}{b_i}+\ldots\Big)P_i+Ce^{-cb_i}R_i ,$$

where $c_i$ is close to $\frac{\log L}{2\pi}$ on average, and $R_i$ comes from the rare configurations. The correction is small in each step, but there are about $\beta$ steps. The product of all factors is, up to a constant,

$$L^{2j}\cdot\frac{b_j}\beta .$$

So the loss of variance in the step $j$ is of order $\frac{1}{b_j}L^{2j}\frac{b_j}\beta=\frac{L^{2j}}\beta$, and at the end $L^j$ is of the order of $r_\beta$. The result is $r_\beta^2/\beta$. Without the correction it would be too large by a factor of order $\beta$.

## Rare configurations

The function may live on configurations with large angles, where the coordinates do not exist. The paper uses observations with cutoffs. If a test on the spins fails, then the spins are moved by an invertible map which lowers the energy, and the move is recorded. So each configuration is a good configuration together with a history of moves. Deleting a history changes $f_i$ along a path, and for $n\geq4$ this change is bounded by the gradient. For $n=3$ there is an obstruction, which is the subject of [Step 8](8-bubbles.md).

## The last grid

At the end there remains a grid with a stiffness of order one, and possibly with very many spins. One must show that it relaxes in a time of order one, for every boundary condition. The decay from [Step 5](5-mass.md) is known only on average over the boundary condition. The paper cuts a rectangle in two halves with an overlap. A boundary condition changes the entropy of the spins only by an amount proportional to the length of the boundary, so in most places the spins do not notice it. Therefore the two ends of the overlap can be coupled for most of its possible positions. One averages over the positions, and the losses of all the cuts can be summed.

## Where to read more

- Second paper: Sections 4 to 7 for the gradient, Sections 9 to 11 for the last grid.
- Lean: [`Statements/Grad`](../lean/SigmaModel/Statements/Grad), [`Statements/Gap`](../lean/SigmaModel/Statements/Gap).

---

[Overview](../README.md) · [← Step 6](6-space-time.md) · [Step 8 →](8-bubbles.md)
