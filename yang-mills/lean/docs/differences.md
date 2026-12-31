# Differences from the paper

[The Lean library](../README.md) · [Correspondence with the paper](correspondence.md)

This page compares the main theorems of the [paper](../../paper/weak-coupling-flow.pdf) with their formal statements in the challenge files, for [Theorem A](../../comparator/Comparator/TheoremA/Challenge.lean) and for [all main theorems](../../comparator/Comparator/Main/Challenge.lean).

## Not formalized, or weaker

- **Lemma 13.2** is not formalized. It is an example, which shows that one cannot replace the cube in Theorem D by the torus. No proof uses it.
- **Theorem E.** The paper also says that the minimizers in a cube are unique and gauge invariant. The formal statement does not contain this. The two least energies are defined as infima, so the theorem does not need it.
- **Constants.** In the joint statement of Theorems A to F the constants may depend on the construction. The paper says that they depend only on $N$. In the separate statement of Theorem A they depend only on $N$, also in Lean.

## The two axioms

- **Axiom 1.** Near flat fields the block average is an infinitely differentiable function of the field, with the bounds of the paper for its derivatives. The paper says real analytic. So in Lean the theorems hold for a larger class of averages. The bridge proves that there is one in this larger class. It does not say that this average is real analytic, although the construction gives this.
- **Axiom 2.** The error in each step may be any fraction $\varepsilon$ of the main term, for $0\lt\varepsilon\leq\frac14$. The axiom of the paper is the case $\varepsilon=\frac14$.
- That Wilson's energy is admissible is a remark in the paper. In Lean it is a part of the construction, and the bridge proves it.

## The theorems

**The correlation length.** For a measure $\mu$ on the infinite lattice, $e^{-1/\xi}$ is the supremum of the quotients

$$
\frac{\mathbb E\lbrack(\Theta\Psi)\ \theta_{e_4}\Psi\rbrack}{\mathbb E\lbrack(\Theta\Psi)\ \Psi\rbrack}
$$

over all continuous and gauge invariant functions $\Psi$ of mean zero which depend on finitely many links in the half-space $x_4\geq0$, and for which the denominator is positive. Here $\theta_{e_4}$ is the translation by one step in time and $\Theta$ is the reflection. The paper uses the spectrum of the transfer operator. That the two definitions agree, for $N\geq2$, $\beta\geq0$ and every limit of tori with even sides, is the theorem [`XiSpectral`](../YMFlow/M2/Statements/Main.lean).

**Theorem A.** The sides of the tori are written out. They are the multiples of $L_1b^M$, where $b$ is the size of a block, $4$ divides $L_1$, and $M$ is the number of steps up to the exit radius. That limits of the measures along such sides exist is a [separate theorem](../YMFlow/Proofs/LimitExists.lean), so the statement is not empty.

**Theorems B, C and F, Corollaries 1.1 and 4.8.** They are stated together, for the same numbers. The constants $c_m$ and $c_m'$ of Theorem C are characterized by their expansion, as in the paper. The theorem says that such numbers exist, that they converge, and that they are the same in Theorem C, in Corollary 1.1 and in Theorem F. The variance $\sigma_m^2$ is given by its formula.

**Theorem D.** The formal statement also says that the event is measurable.

## Where the proof is a different one

| Result | In the paper | In Lean |
|---|---|---|
| Theorem A, the last step | the spectral theorem for the transfer operator | the inequality of Cauchy and Schwarz for the two reflections |
| Section 5, reflection positivity | taken from the literature | proved from Wilson's formula for the measure |
| Section 8, the polynomials $P_j$ | sums over graphs | limits over finite boxes, and Wick's formula |
