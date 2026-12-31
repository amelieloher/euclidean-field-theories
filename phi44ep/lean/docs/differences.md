# Differences from the paper

[The Lean library](../README.md) · [Correspondence with the paper](correspondence.md)

This page compares the main theorems of the [paper](../../paper/phi44eps.pdf) with their formal statements in the two challenge files, on the [measure](../Comparator/Static/Challenge.lean) and on the [dynamics](../Comparator/Dynamics/Challenge.lean).

## In all theorems

- **The Ising model** is the coupling $g=\infty$. Then the mass $\lambda$ stands for $-b$, where $b$ is the parameter of the Ising model in the paper.
- **Thresholds.** *There are absolute constants* $\varepsilon_{\ast}$ *and* $R_{\ast}$ is: for every sufficiently large $R_{\ast}$ there are $\varepsilon_{\ast}\gt0$ and constants which hold for all $0\lt\varepsilon\lt\varepsilon_{\ast}$ and for all couplings $0\lt g\leq\infty$. In Theorems C and D one also chooses a large number $c_1$ before $\varepsilon_{\ast}$. This is what the proof gives.
- **Existence is a conclusion.** Each theorem also says that the objects in it exist: the infinite-volume states, the critical mass as an infimum of a set which is not empty and bounded from below, the susceptibility, and the sums of cumulants.
- **Universal objects are defined at** $g=1$. This concerns the fixed point, the field $\Phi$, the amplitude $\mathcal A(\varepsilon)$, and the exponents. The theorems then say that every coupling $0\lt g\leq\infty$ has the same limits. The theorems about the Langevin dynamics are for finite $g$, and Theorem A.1 is about a dynamics of Ising spins.

## The theorems

**Theorem A.** The coefficient of the flow is an explicit number, and that $g_R$ is a differentiable function of $R$ is part of the statement.

**Theorem C.** The rate of the convergence is written as $\varepsilon-c_1\varepsilon^2$, for every sufficiently large $c_1$. *Not quadratic* means that there is no bilinear form which gives the function on the diagonal.

**Theorem D.** The limit is a probability measure on distributions, with a random variable for each continuous test function of compact support. The convergence of exponential moments is part of the statement. The covariance is a second moment. The expansion of the amplitude is a separate clause.

**Theorem E.** The theorem also says that the pressure exists and has two continuous derivatives at all masses which are a little larger than the critical one, that the magnetization exists, and that the numbers inside the logarithms are positive.

**Theorem F.** Integrability is required at every site, and one clause says that it is enough to require it at the origin. Two solutions with the same initial field and the same noise agree almost surely at all times. A separate lemma of the library gives uniqueness for each path of the noise.

**Theorem G.** The threshold for $\varepsilon$ is chosen before the profile of the wave.

**Theorem H.** $\gamma_2=0.0463\ldots$ is the statement $0.0463\leq\gamma_2\lt0.0464$.

**Theorem A.1.** The critical dynamics is described by limits of responses on tori, as in the text before the theorem. The formal theorem also says that these limits exist. The one sentence of the paper which is not formalized is in Lemma A.2: that the limits are the responses of a heat-bath process on $\mathbb Z^3$.

## Where the proof is a different one

For these results Lean proves the printed statement by another argument.

| Place | In the paper | In Lean |
|---|---|---|
| Sections 9 and 11 | Itô's formula | an integral equation for each path, and Itô's formula in the mean only. No stochastic integral is used |
| Lemma 16.2 | Strassen's theorem on monotone couplings | one explicit coupling of all laws |
| Lemma 20.13 | the inequality of Burkholder, Davis and Gundy | a bound for the fourth moment |
