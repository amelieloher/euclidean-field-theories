# Differences from the papers

[The Lean library](../README.md) · Complete lists: [first two papers](differences-weak-strong.md), [third paper](differences-shf.md)

This page describes the differences between the main theorems of the three papers and their formal statements. The two complete lists also contain the lemmas and the choices of definitions.

## In all theorems

- **Units.** The statements about measurements at a radius $R$ are in units of $R$. The change of variables which connects them with the original equation is not formalized for the first paper. For the third paper it is.
- **The solution** is defined by the Feynman–Kac formula. The library proves that it solves the equation, for initial data which are independent of the later noise, and that two solutions with the same initial data and the same noise agree almost surely at all times.
- **The noise** is a version of the white noise with regular paths. The library proves that every white noise has one.
- **The stationary law.** For the equation with a smooth noise on a torus, the library proves that there is exactly one stationary law, up to constants. For the critical flow the third paper constructs stationary measures, and it is open whether there is only one.
- **The constants.** In general they are chosen after the mollifier and before the limit point. In Theorem C(b) of the third paper two constants do not depend on the mollifier. In Corollary 1.2 of the third paper the constant is chosen after the limit point.

## The first two papers

- **Theorems A and B of the first paper.** That the measured coupling is positive is part of the conclusion. In the statement on the flow, the solutions at the different radii may be arbitrary stationary solutions on one probability space.
- **Theorem B of the second paper, Corollary 1.3.** One constant is used both in the bounds and in the condition on the size of the torus.
- **Theorem C of the second paper.** A strong limit is given by a sequence along which the rescaled solutions converge. That such sequences exist is Theorem 8.1.

*Not formalized:* Remark 5.23 of the second paper, which gives a second proof of a bound, and most of Remark 6.18 of the first paper, which is a comment.

*Weaker in Lean:* six results have an assertion which is weaker than in print. No main theorem needs the stronger form.

| Result | In print | In Lean |
|---|---|---|
| first paper, Lemma 5.2 | stochastic differentials | the identities between expectations which follow from them |
| first paper, Corollary 5.11 | a bound for the supremum over times | the bound at each time |
| second paper, Lemma 4.4 | successive removals of the noise, also at a stationary start | the removal at a stationary start is a separate statement |
| second paper, Lemma 4.9 | new noise outside a region | variables with the right joint law |
| second paper, Lemma 5.11 | squares in any direction | squares parallel to the axes |
| second paper, Proposition 8.3 | a rescaled limit is again a strong limit in units of $R_{\ast}$ | it is a limit along parameters in a larger range |

## The third paper

**Limit points.** In print the theorems are about the critical stochastic heat flow. In Lean they are about every limit point of the mollified equation. The library proves that such limit points exist, and that they have the properties which the paper takes from the literature: invariance, scaling, the mean, independence, and continuity in time. The flow of Tsai is a limit point, so the theorems hold for it. This last step is not formalized, since the flow itself is not defined in the library.

**Theorem A.** The paper describes the limit along every subsequence along which the initial measures converge. In Lean every subsequence has a further subsequence with these properties. Without the uniqueness of the flow, one needs the further subsequence for the convergence of the kernels.

**Uniqueness as a hypothesis.** These five assertions are proved from the hypothesis [`TsaiFacts`](../KPZ/Statements/SHF/Tsai.lean), which says that any two limit points with the same parameter have the same finite-dimensional laws:

- the free energy does not depend on the mollifier (Theorem D);
- the exchange of the limits of small coupling and large time, along all couplings and not only along a sequence (Theorem D);
- the convergence of the velocities as the coupling tends to zero (Theorem 6.3);
- the size of the fluctuations is a function of the parameter of the flow (Theorem C);
- the kernels converge along the whole sequence, and not only along a subsequence.

**Theorem B** is stated for the limits of *two* solutions with the same past and independent futures, since the measurements need them. Corollary 4.2 says that such limits exist, and the library [proves](../KPZ/Proofs/SHF/Main/TheoremBData.lean) that the hypothesis of the theorem can be satisfied for every parameter.

**Theorem E.** The polymer is defined from the limit point by its finite-dimensional distributions, and not from the path measure of Clark and Mian. That it exists and is unique is proved. In part (a) the paper lets $v\to0$. In Lean the convergence holds along every sequence along which the kernels converge to the given limit point.

**Corollary 1.2.** The flow of Berger, Caravenna and Turchi is defined from a limit point by the formula which the paper quotes. That it is their flow is not formalized.

**Theorem F.** The strong limit in the conclusion is one in the sense of [`IsStrongLimit`](../KPZ/Statements/Sec11/Limit.lean) with the constant one. This class is a little larger than the one in Theorem C of the second paper. The library proves the results of that theorem also for the larger class ([`TheoremC.lean`](../KPZ/Statements/Sec11/TheoremC.lean)).

*Not formalized:* Remark 5.4, in which the paper proves nothing, and the closing sentence of Theorem F, which quotes results of the second paper.

## Where the proof is a different one

| Result | In the paper | In Lean |
|---|---|---|
| first paper, Section 5 | Itô's formula | one formula for the change of an expectation along the flow. No stochastic integral is used |
| first paper, Remark 6.7, first step | a recursion over scales | an expansion of the height to second order in the noise |
