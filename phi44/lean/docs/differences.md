# Differences from the paper

[The Lean library](../README.md) · [Correspondence with the paper](correspondence.md)

This page compares the main theorems of the [paper](../../paper/phi44.pdf) with their formal statements in the two challenge files, on the [measure](../Comparator/Static/Challenge.lean) and on the [dynamics](../Comparator/Dynamics/Challenge.lean).

## In all theorems

- *For small* $g$ is: there is $g_0\gt0$ such that the statement holds for all $g$ with $0\lt g\leq g_0$ (Theorems A, B, C, Proposition 1.1, Corollary 1.2), or with $0\lt g\lt g_0$ (Theorems D, E, Proposition 1.3).
- Constants without an index are chosen before $g$. The constants in $O_g$ are chosen after $g$.
- The critical objects are defined, and they are not provided by the theorems. The critical mass is $\lambda_c=\inf\lbrace\lambda:\chi(\lambda)\lt\infty\rbrace$, and $\nu_\infty$ is the limit of $\big(4\pi^2\vert x\vert^2\mathbb E\lbrack\varphi(0)\varphi(x)\rbrack\big)^{-1}$. In Lean every expression has some value, also an infimum of the empty set. So the theorems also say that these objects exist, and no statement can be true by accident.

## The theorems

**Theorem A.** Uniqueness is stated for the *tempered* Gibbs measures at zero external field: almost surely, the averages of $\varphi(x)^2$ over balls around the origin are bounded. Below the critical mass the theorem says that there is a largest such measure, in the stochastic order, and that the mean of $\varphi(0)$ is positive for it.

**Proposition 1.1.** The susceptibility has values in $\lbrack0,\infty\rbrack$. The asymptotics is the limit of $\chi(\lambda)(\lambda-\lambda_c)\vert\log(\lambda-\lambda_c)\vert^{-1/3}$.

**Theorem B.** The theorem holds for all odd $b\geq b_0$. The constant of the cubic error depends on $b$ and not on $g$. The formal statement also says that the integral which normalizes the coupling is finite and positive.

**Theorem C.** The coupling is one law of three fields, the critical field, a free field, and the Gaussian field with the same covariance as the critical one. This law is invariant under translations of all three fields together.

**Corollary 1.2.** The formal statement is stronger. The number $g_0$ does not depend on the exponent $s$ of the Sobolev space, the cube may be rotated, and the length from which the bounds hold is the same for all cubes.

**Theorem D.** The mobility $\eta_\infty$ is defined as a least energy. So the theorem contains the fact that this number is the mobility of the dynamics. The convergence is stated for every solution on every probability space. The theorem also says that the solutions exist and that $\eta_\infty\gt0$.

**Proposition 1.3.** The stiffness $\nu(R)$ is the limit of $\big(\mathcal A_R(p)-\mathcal A_R(0)\big)/\vert p\vert^2$ as $p\to0$. The expansion with an error of the order $\vert p\vert^4$ is a separate statement, [`CriticalSymbolExpansion`](../Phi44/Statements/Foundations/P1b/Gradient.lean).

**Theorem E.** There are three points.

- The gradient is defined first on smooth functions of finitely many spins *with compact support*, and then it is closed. The theorem says that this is possible.
- The spectral subspace of the operator on $\lbrack0,R^{-2}\rbrack$ is described without the spectral theorem: a function $F$ belongs to it if all powers of the operator can be applied to it and if the $n$-th power has at most the norm $R^{-2n}\Vert F\Vert$, for all $n$.
- Since $\eta_\infty$ is a least energy by definition, the inequality of the theorem and the claim that its constant is the best one are close to the definition. The content is in Theorem D, in Proposition 1.3 and in the statement [`MobilityEqLimit`](../Phi44/Statements/P1b/MobilityLimit.lean), which says that the least energy is the limit of the mobilities at finite lengths.

## Where the proof is a different one

For these results Lean proves the printed statement by another argument.

| Result | In the paper | In Lean |
|---|---|---|
| Proposition 7.14, dependence on a parameter | one differentiates an equation | a maximum principle, and bounds for the difference quotients |
| Proposition 7.13, one of the lattice sums | an estimate on an annulus | a count of lattice points |
| Lemma 13.1, the dynamics on a torus is reversible | Itô's formula | a finite-dimensional gradient diffusion, without stochastic integrals |
| Theorem D, the limit of the martingale part | Itô's formula and a change of time | Itô's formula along dyadic times, and a direct estimate of the characteristic function |
