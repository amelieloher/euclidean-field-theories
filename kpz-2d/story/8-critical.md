# Step 8. The critical window

[Overview](../README.md) · [← Step 7](7-meeting.md)

The third paper removes the short length $\varepsilon$. What remains is a flow which has no parameter except one length.

![The stationary density at three scales](../figures/zoom.png)

*Three simulations of the density* $e^H$, *for a height which has grown for a long time and is then smoothed a little. The size of the picture is always the same, and the strength of the noise is different. So the picture is much smaller than* $R_{\ast}$, *of a similar size, and much larger. In the first picture half of the mass lies on 29 percent of the area, in the second on 11 percent, and in the third on 0.3 percent.*

## The limit

Let $\varepsilon\to0$. If $v$ is fixed, then $R_{\ast}=\varepsilon e^{2\pi/v}$ tends to zero, and one sees only strong coupling. If $v$ is too small, one sees a linear equation. In between one can choose $v$ such that $R_{\ast}$ stays fixed. This is the *critical window*. In it,

$$\frac1v-\frac1{2\pi}\log\frac R\varepsilon=\frac1{2\pi}\log\frac{R_{\ast}}R .$$

Both terms on the left tend to infinity. The noise $v$ and the length $\varepsilon$ disappear from the formula, and only $R_{\ast}$ is left. The coupling is small at small scales, however far one goes down. In physics this is called asymptotic freedom.

The kernels of the equation for $e^H$ converge in law to random measures on pairs of points, the critical stochastic heat flow. [Caravenna, Sun and Zygouras](https://doi.org/10.1007/s00222-023-01184-7) constructed it as the limit of polymers on a lattice. [Tsai](https://arxiv.org/abs/2410.14657) characterized it and proved the convergence for the equation.

## What the paper adds

**A stationary measure.** To measure the coupling one needs a state which the flow preserves. The paper takes the stationary interface on a torus, lets $\varepsilon\to0$ and lets the torus grow. The measures $e^H$ are divided by their mass near the origin. The paper proves that they converge in law along subsequences, and that the law of the limit is preserved by the flow, up to a constant factor.

**The coupling at all scales.** On this measure the coupling is measured as before. The bounds which are needed from the first two papers hold uniformly in $\varepsilon$ if $R_{\ast}$ is fixed, and the paper proves that the measurements converge. So the bounds hold in the limit. The result is

$$\Big\vert\frac1{g_R}-\Big(\frac1{2\pi}\log\frac{R_{\ast}}R\Big)_+\Big\vert\leq C\qquad\text{for every }R\gt0 .$$

**Large times.** Smooth the flow at both ends and take the logarithm. It decreases linearly in time. In terms of the parameter $\theta$ which one uses for the critical flow, the rate is $\gamma_0e^\theta$, where the number $\gamma_0\lt0$ does not depend on the shape of the noise. Its fluctuations grow as in [step 6](6-strong.md). The paths of the flow travel over the distance $\sqrt{TA(T)}$, and after rescaling one obtains the limits of [step 7](7-meeting.md).

## The new difficulty

The flow is a measure in both of its end points. To compose two pieces one has to integrate over the point at which they are joined, and this is not defined for measures. One must first separate the pieces by a short time $\varsigma$ without noise, and show that this changes little.

Measure the time in units of $R_{\ast}^2$. The *junction estimate* of the paper says that the noise during the short time $\varsigma$ multiplies a kernel by a random factor $\Xi$ with

$$\mathbb E\lbrack(\Xi-1)^2\rbrack\leq\frac C{1+\log(2/\varsigma)} .$$

For a kernel with two fixed end points, the short time must keep a distance of at least $\varsigma/2$ from both ends.

This is again the flow of the coupling. The noise during the time $\varsigma$ acts with the strength which it has at the scale $\sqrt\varsigma$, and this strength is of the order $1/\log\frac1\varsigma$.

## What is open

The stationary measure may depend on the subsequence. All results hold for every limit, with the same constants, but the paper does not prove that there is only one.

## Where to read more

- Third paper: Section 3 for the junctions, Section 4 for the stationary measure, Section 5 for the coupling, Sections 6 and 7 for large times.
- Lean: [`SHF/Junction.lean`](../lean/KPZ/Statements/SHF/Junction.lean), [`SHF/Stationary.lean`](../lean/KPZ/Statements/SHF/Stationary.lean) and [`SHF/Coupling.lean`](../lean/KPZ/Statements/SHF/Coupling.lean).

---

[Overview](../README.md) · [← Step 7](7-meeting.md)
