# Step 6. Strong coupling

[Overview](../README.md) · [← Step 5](5-flow.md) · [Step 7 →](7-meeting.md)

**In the argument** a path searches for favorable regions, and the fluctuations grow without end. Now there is no small number, and the second paper uses other tools.

## Paths in a random medium

The function $e^H$ solves a linear equation, and its solution is a sum over paths. We measure lengths in units of $R_{\ast}$ and times in units of $R_{\ast}^2$. Let the interface grow from a point, and look at its height above this point at the time $T$. It is the logarithm of a sum over the paths which return to this point, and each path collects the noise along its way. The noise is switched off during the first and the last unit of time. Subtract the height which one would have without noise. The result is the *gain* $G_T$, the part of the height which is due to the noise. Let $A(T)$ be one plus its standard deviation.

Three facts replace the expansion.

- The sum over paths is positive, and paths can be cut and joined.
- The noise in disjoint intervals of time is independent.
- If one tilts all paths, then the law of the noise does not change. The only change is a cost, which is quadratic.

If each interval of time contributes about the same, then the second fact gives at most the growth of a random walk, $A(T)\approx\sqrt T$.

## The fluctuations grow

A path with *fixed* ends gains less than a piece of the same length of a very long path, since the long path chooses where it begins and ends the piece. Let $D(t)$ be the mean of this difference, for pieces of length $t$. The proof follows the larger one of the two numbers $A(t)$ and $1+D(t)$.

Suppose that this number does not grow over a very long range of times, from $s$ to $e^\ell s$, with a large $\ell$, and let $b$ be its size in this range. Then one can show that the gain over an interval of length $s$ with fixed ends fluctuates much less than $b$. So it is the difference $D(s)$ which has the size $b$.

Now look at a piece of length $s$ of a very long path. It could do even better. During the time $e^{0.9\ell}s$ the path can move over a region which contains $e^{0.9\ell}$ separate squares, and in each of them the noise is independent. One shows that a single square offers a gain which is better than the mean gain of the long path, by a small multiple of $b$, with probability at least $e^{-0.88\ell}$. So among $e^{0.89\ell}$ squares there is almost surely one which is better. If one sends the path through the best one, the loss before and after the piece is much smaller. So the mean height of the long path is larger than it is. This is a contradiction.

A second argument shows that $A(t)$ itself grows, and not only the larger one of the two numbers.

The number of squares is a ratio of areas, so this is the place where the dimension enters.

## But not like a square root

Divide the time into blocks, and change the noise in one block at a time. The sum of the mean squares of the effects bounds the variance. This is the inequality of Efron and Stein. Each effect has about the size of the fluctuations of one block, and this gives the square root. It counts an interaction of $k$ blocks $k$ times.

So one groups neighboring blocks. If they interact, then the sum over the groups is smaller. To see that they do, move the noise of one block sideways by a large distance. The path then meets a different noise there, so on average the new effect of the block is almost uncorrelated with the old one. But if one moves the noise of the neighboring blocks along, gradually, then the path can follow at a small cost, and the effect is nearly the same. So the effect of a block depends on its neighbors. Each grouping makes the sum smaller by a fixed factor, up to a small error, and this improves the exponent.

## The coupling

A path which goes to the distance $r$ and comes back pays about $r^2/T$ and gains about $A(T)$. So it goes as far as

$$\mathsf r(T)=\sqrt{TA(T)} .$$

With $T=R^2$, and on a torus which is large compared with $\mathsf r(T)$, this gives the three measurements up to constants:

| | is about | because |
|---|---|---|
| the diffusivity $\mathsf N_R$ | $A$ | the density spreads over $\mathsf r(T)$, and $\mathsf r(T)^2/T=A$ |
| the variance at a point | $A^2$ | the height fluctuates by $A$ |
| the noise $\mathsf Q_R$ | $A^3$ | a covariance $A^2$ over an area $\mathsf r(T)^2=TA$, divided by $T$ |

In the ratio $g_R=\mathsf Q_R/\mathsf N_R^3$ the unknown $A$ cancels. So the coupling is bounded from above and from below, although we do not know how fast the fluctuations grow.

## Where to read more

- Second paper: Section 3 for a sketch, Sections 5 and 6 for the growth, Section 7 for the measurements.
- Lean: [`Strong/TheoremA.lean`](../lean/KPZ/Statements/Strong/TheoremA.lean), [`Strong/TheoremB.lean`](../lean/KPZ/Statements/Strong/TheoremB.lean), and the folders [`Sec09a`](../lean/KPZ/Statements/Sec09a), [`Sec09b`](../lean/KPZ/Statements/Sec09b) and [`Sec10`](../lean/KPZ/Statements/Sec10).

---

[Overview](../README.md) · [← Step 5](5-flow.md) · [Step 7 →](7-meeting.md)
