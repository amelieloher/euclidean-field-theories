# Step 5. The flow

[Overview](../README.md) · [← Step 4](4-step.md) · [Step 6 →](6-strong.md)

**In the argument** the errors are small in each step. There are about $1/v$ steps, so this is not enough.

## An expansion in the right variable

An expansion in powers of $v$ is useless at the scale $R$. Its coefficients contain powers of $\log\frac R\varepsilon$. The paper expands in powers of $u_R$ instead. By [step 4](4-step.md) one can replace the attractions in the expansion by attractions with a larger range $r$ and with the strength $u_r$. In the first terms of the expansion $r$ is close to $R$, and in later terms it is smaller, so that the errors of the replacements can be summed. One compares the results for more and more terms, and obtains coefficients which are bounded.

**More particles.** The density has mass one at all times, and this creates new particles in the equation. For a pair at the positions $x_1,x_2$ one obtains two more particles, and the attraction becomes

$$w_{12}-2w_{13}-2w_{23}+3w_{34} ,\qquad w_{ij}=w(x_i-x_j) .$$

The weights have the sum $1-2-2+3=0$. This is important below. Each further order brings two more particles.

**The unknown law.** The expansion expresses the law of the particles at the scale $R$ by their law at a larger scale. This law is not known either. The paper goes up by $N$ steps, and there it simply uses the law of free particles. This is wrong by an amount of order one. But both are probability laws, so the error has the total mass zero. The zero sum of the weights and the symmetry between the particles keep it so. If one also controls how far the error spreads, then diffusion makes it exponentially small in the number of steps. With $N$ of the order $\log\frac1{u_R}$ it is negligible.

So the paper uses only a window of scales above $R$. All that happens below $R$ is contained in the number $u_R$.

## Two orders are needed

The result is

$$\frac1{g_R}=\frac1{u_R}+c_0+c_1u_R+O\Big(u_R^2+\Big(\frac\varepsilon R\Big)^\theta+\Big(\frac RL\Big)^\theta\Big) ,$$

with two numbers $c_0$ and $c_1$ and an exponent $\theta\gt0$ which depend only on the shape of the noise. The last two errors come from the shape of the noise at the smallest scales and from the finite torus.

![Sums of errors](../figures/errors.svg)

*The sum of the errors over all doublings of the scale, for a flow which ends at the coupling* $0.3$. *If the error of a doubling is of the order* $u_R$, *then the sum is not bounded as* $v\to0$. *If it is of the order* $u_R^2$, *it is bounded.*

Compare two successive scales $R$ and $2R$. The constant $c_0$ cancels. The exact flow gives

$$\frac1{u_R}-\frac1{u_{2R}}=\frac{\log2}{2\pi} ,\qquad\text{hence}\qquad u_R^2\leq\frac{2\pi}{\log2}\big(u_{2R}-u_R\big) .$$

So both errors, $c_1(u_{2R}-u_R)$ and $O(u_R^2)$, are bounded by the increase of $u$ in this step. The increases add up to at most the last value of $u$. The other two errors form geometric series, one from each end of the range. This proves Theorem A.

If one only knew $1/g_R=1/u_R+c_0+O(u_R)$, then the errors could add up to a multiple of $\log\frac1v$.

## The second coupling

Theorem B measures the coupling from the motion of the interface over a short time. The nonlinearity is read from the difference between the forward and the backward dynamics, which vanishes for a linear equation. The same expansion applies. The difficulty is to show that the leading coefficient is not zero, for tori of every size. Its derivative in the time of observation, at the time zero, turns out to be a sum of squares. So the coefficient is positive for a short time of observation.

## Where to read more

- First paper: Section 6 for the expansion and Theorem A, Section 7 for Theorem B.
- Lean: [`Sec05/Interval.lean`](../lean/KPZ/Statements/Sec05/Interval.lean), [`Sec06/Contraction.lean`](../lean/KPZ/Statements/Sec06/Contraction.lean), [`Sec06/Step.lean`](../lean/KPZ/Statements/Sec06/Step.lean) and [`Weak/TheoremA.lean`](../lean/KPZ/Statements/Weak/TheoremA.lean).

---

[Overview](../README.md) · [← Step 4](4-step.md) · [Step 6 →](6-strong.md)
