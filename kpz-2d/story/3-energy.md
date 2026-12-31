# Step 3. The energy bound

[Overview](../README.md) · [← Step 2](2-two-particles.md) · [Step 4 →](4-step.md)

**In the argument** we only counted pairs on average. The proof needs a bound for the random density itself.

![Pairs of particles in a simulation](../figures/pairs.svg)

*The number of pairs at a given distance in a simulation, compared with free particles. The lines are a numerical version of the first-order formula. Such a formula is what one wants to prove, and the bound of this page is what one needs first.*

## What is hard

Let $m$ be the random density at the scale $R$. The energy

$$\iint w(y-z)m(y)m(z)dydz$$

should be of the order $u_R$, in units of $R$. A bound by a constant would not suffice, since the energy will be the small parameter of an expansion. All moments are needed. And the bound must not depend on the number of scales between $\varepsilon$ and $R$, which is not bounded.

One could try an induction from $\varepsilon$ to $R$. In each step one would lose a little, and there are about $1/v$ steps.

## What the paper does

It works on one scale only, and it uses that the interface is stationary.

**The best constant.** Take $R$ as the unit of length. The density of pairs at a distance of about $r$ or less is

$$D_r=\iint\rho_r(y-z)m(y)m(z)dydz ,$$

where $\rho_r$ is a bump of width $r$ and of integral one. By step 2 it should be of the order $u_R/u_r$. To bound its moment of order $p$, choose $q\gt p$, and let $M$ be the best constant in the bound

$$\mathbb P\Big\lbrack D_r\gt K\frac{u_R}{u_r}\Big\rbrack\leq\frac M{K^q} ,$$

for all $K\gt0$ and all $r$ between $\varepsilon$ and $R$. It is finite, because $\varepsilon$ is fixed. But it could be huge.

**Run the interface for a short time.** The law of the height, up to constants, is the same afterwards. The time is $BR^2/K$ with a large constant $B$. For $K\leq B$ there is nothing to prove, since probabilities are at most one. For $K\gt B$ there are two cases.

- *Much energy was spent on the way.* Then the density of close pairs was very large for some time. By the bound itself this has at most the probability $CM(u_RB)^qK^{-q}$.
- *Little energy was spent.* Then the particles behave almost like particles which only attract each other. For those there is an explicit bound of the transition density. It is the heat kernel, times a factor of the form $u/u_r$ for each pair which is close at the beginning or at the end. One applies it to $k$ pairs at once, where $k$ is larger than $q+2$. The probability is at most $CMB^{q-k}K^{-q}$.

**The loop closes.** Choose first $B$ so large and then $u_R$ so small that the two factors in front of $MK^{-q}$ are at most $\frac14$ each. Then $M\leq\max\big(B^q,\frac12M\big)$. Since $M$ is finite, $M\leq B^q$.

So a bound which could depend on everything is improved by running the equation, and the improvement removes the dependence. In other models of this kind one proves such a bound by an induction over all scales. Here stationarity replaces the induction.

## Where to read more

- First paper: Section 4 for a sketch, and Propositions 5.5 and 5.10.
- Lean: [`Sec05/Kernel.lean`](../lean/KPZ/Statements/Sec05/Kernel.lean) and [`Sec05/Energy.lean`](../lean/KPZ/Statements/Sec05/Energy.lean).

---

[Overview](../README.md) · [← Step 2](2-two-particles.md) · [Step 4 →](4-step.md)
