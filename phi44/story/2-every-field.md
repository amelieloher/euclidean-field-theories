# Step 2. Every field

[Overview](../README.md) · [← Step 1](1-observation.md) · [Step 3 →](3-one-step.md)

**In the argument** this step is missing. The paper calls it its hardest estimate.

## What is hard

The Hessian contains the potential $\lambda+3g\varphi^2$, which is negative where the field is small. We need that the next step is an integral against a law with a strictly convex energy, and we need this at *every* observed field, not only at typical ones.

At the zero field the Hessian is close to that of a free field. At other fields the potential is larger, so one expects a larger Hessian. But if the lower bound loses a small constant in one step, then the next step multiplies this loss by $b^2$, and after a few steps nothing is left. So the lower bound must reproduce itself exactly, with some room.

## What the paper does

**A weight.** Compare the Hessian at a field $\varphi$ with the Hessian at zero, and call the difference $D$. At each scale the paper records by a function $w(x)\in\lbrack0,1\rbrack$ where the coefficient has increased. The induction hypothesis says

$$D\geq\gamma w+\delta\Delta_w ,\qquad\langle f,-\Delta_wf\rangle=\sum_{x,y}w(x)e^{-\varrho\vert x-y\vert}(f(x)-f(y))^2 .$$

So the Hessian has gained the potential $\gamma w$, and it may have lost a little stiffness near the same places. The loss is small, because $\delta$ is a small number.

**The gain is a capacity.** One step of coarse-graining is a minimization, by [Step 1](1-observation.md). If one freezes the coefficient at one field, then the minimum runs over functions on the lattice, and it has a classical meaning. Imagine that the weight $w$ describes a conductor which is connected to the earth. Bring a block to the potential one. The energy which this costs is the *capacity* of the conductor, seen from this block. The new weight of the block $y$ is a number of this kind. The function $u$ pays for its values on the conductor, and it pays if it is not one near the block:

$$\bar w(y)=\frac c{b^2}\min_u\Big\lbrace\langle u,(D-\delta\Delta_w)u\rangle+\langle u-\iota_y,(-\Delta+b^{-2})(u-\iota_y)\rangle\Big\rbrace .$$

Here $\iota_y$ is a function which is one near the block.

**It reproduces itself with room.** Proposition 7.7 says that the new difference satisfies

$$\bar D\geq2\gamma\bar w+\tfrac\delta2\Delta_{\bar w} .$$

The gain has doubled and the loss has been halved. In the true step the coefficient is not frozen at one field. For the observation $\varphi'$ the paper evaluates $D$ and $w$ at the field which minimizes $H_m(\varphi)+\frac12\vert T\varphi-\varphi'\vert^2$, and the room pays for the fluctuations around this field. Moreover $\bar w(y)$ is at least a constant times the average of $w$ over the block, so what has been gained is not forgotten.

As a result, at every scale and at every field,

$$H_m''\geq c(-\Delta)-Cg_m .$$

The law which is used in a step has the additional term $T^{\ast}T$ in its Hessian. This term controls the averages over the blocks, and $-\Delta$ controls the differences inside a block. So

$$H_m''+T^{\ast}T\geq c(-\Delta+b^{-2}) ,$$

and each step is an integral against a strictly log-concave law. There is no expansion into polymers, and fields which are unusually large need no separate treatment.

## Where to read more

- Paper: Section 7. The weights are in Definition 7.3, the capacity in Proposition 7.7, and the unfrozen step in Proposition 7.13.
- Lean: [`Statements/S7`](../lean/Phi44/Statements/S7) and [`Statements/S7b`](../lean/Phi44/Statements/S7b).

---

[Overview](../README.md) · [← Step 1](1-observation.md) · [Step 3 →](3-one-step.md)
