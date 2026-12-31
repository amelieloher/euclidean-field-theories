# Step 1. Observe the field

[Overview](../README.md) · [Step 2 →](2-exact-step.md)

**In the argument** the field is averaged over blocks. For a field with values in a group this needs some care.

## What is hard

A link carries a matrix of the group SU(N), and the average of several such matrices is in general not in the group. Moreover, one may only compare links after one has transported them to the same point, and the transport depends on the field itself. The average should respect gauge invariance: if one changes the gauge of the fine field, then the average should only change its gauge.

## The average

The averages come from OpenAI's [construction](https://github.com/yang-mills-group/OpenAI-YM-20261028) of the theory. We describe what they do near a flat field. A link of the coarse lattice has the length $b$. Take the product of the $b$ fine links along it. Do the same for parallel paths nearby, transport the results to the same place, and take an average in the group. Then multiply each coarse link by an independent noise, which is a random element of the group near one. Its density is proportional to $e^{-\beta_m\rho}$, where $\beta_m$ is a number which the construction gives for each step, with $\beta_0=\beta$.

If one writes $U=\exp(A)$ and keeps only the linear part, then the average is a sum of $A$ along the path, with some smoothing, up to a gradient.

As in the other papers of this repository, no field is thrown away. All fields $U_0,U_1,U_2,\ldots$ live on one probability space, and $U_m$ is an *observation* of the field $U_0$ at the length $b^m$. Each $U_m$ has a law with a density $e^{-H_m}$, and this law is gauge invariant.

## What is used

The paper uses two properties of the averages.

- **The average.** It has a finite range, it respects the gauge and the symmetries of the coarse lattice, it is smooth near flat fields, and its linear part is the one described above.
- **The energy.** Where all plaquettes of $U_m$ are small, the energy $H_m$ is a number $\beta_m$ times a local function, up to something smaller. Where they are large, there are only lower bounds. In each step $\beta_m$ decreases by about $\kappa\log b$, with an error of at most a quarter of this.

The second property is far from what is needed. There are about $\beta$ steps, and with an error of a quarter in each step one would not even know the exponent in $R_e$. The paper finds the exact flow.

The two properties are stated as axioms in the paper. In the formalization they are proved from the code of the construction.

## Where to read more

- Paper: Section 2, and Appendix A for the relation with the construction.
- Lean: [`Defs/Construction.lean`](../lean/YMFlow/Defs/Construction.lean) for the two properties, [`bridge`](../bridge) for their proof.

---

[Overview](../README.md) · [Step 2 →](2-exact-step.md)
