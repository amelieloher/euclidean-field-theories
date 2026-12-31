# Step 6. The worst environment

[Overview](../README.md) · [← Step 5](5-two-lengths.md) · [Step 7 →](7-exponent.md)

**In the argument** the environment is averaged. Here is why no environment can spoil this.

## What is hard

Two numbers describe the relaxation at the length $r$.

- The **annealed** number $\bar a(r)$ is the inverse of the mobility of a wave of length $r$, for the source zero. It is an average.
- The **quenched** number $N_r$ is the worst relaxation time at the length $r$, over **all** sources, in units of $r^\alpha$. A larger time is allowed where the source is large.

It is easy to see that $\bar a(r)\le CN_r$. For the other direction a supremum over all environments must be bounded by an average, with the same constant at all lengths. If this constant grew by a fixed factor from one length to the next, then it would change the exponent.

## What the paper does

The hypothesis of the second induction is that at all smaller lengths $s$

$$N_s\le C_{\star}\bar a(s/\Lambda) ,$$

where $\Lambda$ is a large constant. Since $\bar a$ does not decrease with the length, this is a little stronger than $N_s\leq C_{\star}\bar a(s)$.

There are two estimates which connect the lengths.

**From long to short lengths.** Take a wave which relaxes at the length $\ell$, and look at the gradient of its slow part through the observation at a length $s$. If $s$ is shorter than $\ell$, then at most about the fraction $1/\bar a(s)$ of the energy is visible, up to powers of a logarithm. The rest is motion at still shorter lengths. If $s$ is much longer than $\ell$, the profile $b$ of the wave is smooth, and the mobility has not changed much up to the length $\ell$, then the visible gradient is close to $b/a$. This is the homogenization statement of the paper: seen from the length $s$, the slow part looks like the wave itself, divided by the resistance.

**From short to long lengths.** Suppose that the mobility changes little near the length $\ell$ and that the hypothesis holds up to there. Then at the larger length $R=\Lambda^k\ell$

$$N_R\le C\Big(\Lambda^{\alpha k}\bar a(\ell)+\frac1\Lambda\sup_{s\le R}N_s\Big) .$$

The first term contains only the average. The second one contains the worst case, but it has gained the factor $\frac1\Lambda$.

**How the loop closes.** Both estimates need a length around which the mobility changes slowly. The resistance does not decrease, and on the whole it can only grow slowly. So in every long window of lengths there is such a length. To reach a new length $R$, choose such an $\ell$ in the window before $R$, and apply the second estimate at a length $R_1\leq R/\Lambda$. Up to $R_1$ the hypothesis is already known, and the factor $\frac1\Lambda$ makes the second term small. From $R_1$ to $R$ the cost $N$ grows at most by a constant factor, because the coupling is small, and $\frac1\Lambda$ beats this factor too. So the hypothesis holds at $R$ with the same constant $C_{\star}$.

So the constants are chosen in this order: first $k$ and $\Lambda$, then $C_{\star}$, then how small the coupling must be, and at the end $\varepsilon$.

## Where to read more

- Paper: Section 17, Theorem 17.9. An overview is in Section 4.
- Lean: [`Statements/S17`](../lean/Phi44Eps/Statements/S17).

---

[Overview](../README.md) · [← Step 5](5-two-lengths.md) · [Step 7 →](7-exponent.md)
