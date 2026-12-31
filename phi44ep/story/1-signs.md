# Step 1. Signs

[Overview](../README.md) · [Step 2 →](2-coupling.md)

**In the argument** a few numbers describe the field at the length $R$. Here is why one may forget the rest, for every coupling.

## What is hard

The coupling $g$ is not small. For the Ising model it is even infinite. So one cannot expand in $g$ at short lengths, and one cannot use lower bounds for the second derivative of the energy, as in [dimension four](../../phi44/story/2-every-field.md).

## The field at the length $R$

The operator $(-\Delta)^{\alpha/2}$ is an integral over the heat flow:

$$(-\Delta)^{\alpha/2}=c_\alpha\int_0^\infty(1-e^{t\Delta})t^{-1-\alpha/2}dt .$$

Let $D_R$ be the part of the integral of $c_\alpha e^{t\Delta}t^{-1-\alpha/2}$ over the times $t\gt R^2$. This is the interaction beyond the distance $R$. The *observation* of the field at the length $R$ is

$$h_R=D_R\varphi+\text{independent Gaussian noise with covariance }D_R .$$

It is a smooth average of the field at the length $R$, with some noise. The noise is chosen such that two things happen. First, the observations at all lengths fit together: the noises at different lengths are correlated in such a way that an observation at a larger length is obtained from one at a smaller length by a linear map and new independent noise. Second, if one knows $h_R=h$, then the field has the energy

$$\text{old energy}+\tfrac12\langle\varphi,D_R\varphi\rangle-\langle h,\varphi\rangle .$$

So to condition on the observation is to cut off the interaction beyond $R$ and to add a *source* $h$. The source $h=0$ gives the field with the interaction cut off. The other sources will be the environments in [Step 5](5-two-lengths.md).

## The equations and their signs

Increase $R$. New bonds of length about $R$ appear, and all correlations change. For the cumulants at $h=0$ one gets an exact equation, which is a version of the equation of [Polchinski 1984](https://doi.org/10.1016/0550-3213(84)90287-6). A new bond does one of two things. It joins two cumulants, neither of a higher order than the one which we follow, or it closes a loop on one cumulant of the next order.

The second effect is the problem. The equation for the two-point function contains the fourth cumulant, the equation for the fourth contains the sixth, and so on.

Now the sign helps. The interaction is ferromagnetic at every length: it favors spins which are equal. For such a model with a quartic energy, or for Ising spins, the cumulants of order $2n$ at $h=0$ have the sign $(-1)^{n-1}$ or vanish. For the Ising model this is a theorem of [Shlosman 1986](https://doi.org/10.1007/BF01221652). [Camia, Jiang and Newman 2023](https://doi.org/10.1007/s00220-023-04693-x) proved that the absolute values of these cumulants also increase with the interaction (see also their [corrected proof](https://arxiv.org/abs/2611.09151)). So the two effects have opposite signs, and the unknown cumulant of the next order can be left out in one direction. The equations become inequalities which close.

A second fact of this kind controls all sources at once. The covariance of two spins is not negative for any source, and it is largest for the source zero, even if the source changes its sign. The second part is a theorem of [Ding, Song and Sun 2023](https://doi.org/10.1007/s00440-022-01132-1) for Ising spins, and it passes to quartic spins.

## Where to read more

- Paper: Section 5, and Section 2 for the overview.
- Lean: [`Statements/S5`](../lean/Phi44Eps/Statements/S5).

---

[Overview](../README.md) · [Step 2 →](2-coupling.md)
