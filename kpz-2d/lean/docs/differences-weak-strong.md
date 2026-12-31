# Differences from the first two papers, in detail

[The Lean library](../README.md) · [Summary](differences.md) · [Third paper](differences-shf.md)

This is the complete list for the [paper on weak coupling](../../paper-weak/KPZ-weak.pdf), called paper 1, and the [paper on strong coupling](../../paper-strong/KPZ-strong.pdf), called paper 2. The first section has what is not formalized, or weaker in Lean. The proofs of the main theorems do not need it. In all other entries the formal statement is equivalent to the printed one, or stronger, or it is a choice which is explained.

## Assertions which are not formalized, or weaker in Lean

1. **Paper 2, Remark 5.23** is not formalized. It is a second proof, through a convexity inequality for Gaussian
   variables, of the bound $\gamma\le-c$, which Corollary 5.22 proves ([`Strong.NegativeVelocity`](../KPZ/Statements/Strong/Velocity.lean#L51)).
2. **Paper 1, Remark 6.18** is commentary. Its first sentence, that the constant of Proposition 6.17 stays valid if
   $u_\star$ is decreased, is immediate from the form of [`Weak.SummationOverScales`](../KPZ/Statements/Weak/Measurements.lean#L100), in which $u_\star$ occurs only
   in a hypothesis. The rest explains why a bound to first order would not suffice, and is not formalized.
3. **Assertions which are weaker in Lean.**
   - **Paper 1, Lemma 5.2** gives stochastic differentials. In Lean
     ([`ValueAlongFlow`](../KPZ/Statements/Sec05/Value.lean#L73)) it is the family of identities between
     expectations at fixed times which follow from them, for a general function $G(\mathcal Y_t)$ and with an
     exponential weight. The martingale terms have mean zero and do not appear.
   - **Paper 1, Corollary 5.11** bounds the $L^p$ norm of $\sup_{t\le T}\vert\mathcal Y_t\vert$. In Lean
     ([`HeightChange`](../KPZ/Statements/Sec05/Energy.lean#L121)) the bound holds for each $t\le T$, with one
     constant. Every application in paper 1 is at one time.
   - **Paper 2, Lemma 4.4.** The comparison of probabilities after $k$ successive removals
     ([`Removal.partEvents`](../KPZ/Statements/Sec08/Removal.lean#L163)) is for removals of the middle half of an
     interval. For the removal at a stationary start, the change of law and the bounds for the ratio are proved
     ([`Removal.partStationary`](../KPZ/Statements/Foundations/StationaryRemoval.lean#L86),
     [`Removal.partStationaryChange`](../KPZ/Statements/Foundations/StationaryRemoval.lean#L133)), but the case in
     which it is one of the $k$ removals is not stated.
   - **Paper 2, Lemma 4.9** ([`Resampling`](../KPZ/Statements/Sec09b/Resampling.lean#L75)) is stated for random
     variables: the resampled masses are assumed to have, together with the $M_i'$, the joint law of the original ones.
     That replacing the noise off a region gives this equality of laws is not proved. Paper 2 uses the lemma in
     Section 7, for the bound (e.measurements.resample). The Lean proofs of Section 7 do not use it: they compare with
     the masses restricted to the two regions, which are independent.
   - **Paper 2, Definition 5.10 and Lemmas 5.11 and 5.19.** The formal definition of a level
     ([`IsLevel`](../KPZ/Defs/Sec09a/Level.lean#L82)) allows all parameters in the two-sided window, which contains
     those of paper 2 (no. 6). Lemma 5.19 gives a level in this sense. In Lemma 5.11 the squares are parallel to the
     axes, as in its only application; the printed lemma does not specify this.
   - **Paper 2, Proposition 8.3**
     ([`strong_limit_rescale_and_moments`](../KPZ/Statements/Sec11/Units.lean#L24)). The rescaled pair is again a
     limit along a sequence with parameters in the two-sided window
     ([`IsStrongLimit`](../KPZ/Statements/Sec11/Limit.lean#L71)). That it is a strong limit in the sense of
     paper 2, along strengths $v\le V$ in units of $R_{\ast}$
     ([`Strong.IsStarStrongLimit`](../KPZ/Statements/Strong/TheoremC.lean#L34)), is not stated.

## Units and parameters

4. **Paper 1 in units of $R$.** Paper 1 states its results in physical units, and its proofs take the radius as the
   unit of length. The Lean statements are all in units of $R$: at the radius $R$ the measurements are those of every
   stationary law with cutoff $\varepsilon/R$ on the torus of side $L/R$ ([`IsStationaryLaw`](../KPZ/Defs/StationaryLaw.lean#L43)), and the observation time
   $R^2$ becomes $1$. The quantities of Definition 1.1 are unchanged by the parabolic scaling
   $(t,x)\mapsto(R^2t,Rx)$, under which the equation keeps its form with the cutoff $\varepsilon/R$. This scaling is
   not formalized.
5. **The weak range.** Theorems A and B of paper 1 assume $0\lt u_R\le u_\star$, with $u_R$ given by its formula
   $1/u_R=1/u_\varepsilon-(2\pi)^{-1}\log(R/\varepsilon)$ ([`Weak.runningCoupling`](../KPZ/Defs/Observation/Weak.lean#L60)), as printed. The other statements
   of paper 1 which assume $u\le u_\star$ use the hypothesis [`WeakCoupling`](../KPZ/Statements/Sec05/Basic.lean#L54), in which $u$ is
   the value of the problem for two particles at the cutoff $\varepsilon/R$ ([`referenceCoupling`](../KPZ/Defs/Disk.lean#L51)). Once $u_\star$ is small, the
   printed hypothesis implies this one and the two values of $u$ agree
   ([`Weak.weakCoupling_of_runningCoupling`](../KPZ/Proofs/Weak/TheoremA.lean#L81)). In Lean $u_\varepsilon$ ([`cutoffCoupling`](../KPZ/Defs/Disk.lean#L58)) has a value for every $v$; it is
   either $0$ or at least $v$ ([`Weak.cutoffCoupling_eq_zero_or_le`](../KPZ/Proofs/Weak/TheoremA.lean#L64)), so the hypothesis $0\lt u_R\le u_\star$ forces
   $v\le u_\star$, as the paper notes. Lemmas A.4 to A.7, like the statements for $L\ge8$ which they extend (no. 17),
   assume instead that $(\varepsilon/R,v)$ lies in the window $\mathfrak F(C_0)$ given by $v\le C_0$ and
   $1/v\ge(2\pi)^{-1}\log(R/\varepsilon)-C_0$, for any $C_0\ge1$ ([`Window`](../KPZ/Statements/Window.lean#L32));
   once $u_\star$ is small, the hypothesis [`WeakCoupling`](../KPZ/Statements/Sec05/Basic.lean#L54) implies that
   $(\varepsilon/R,v)$ lies in $\mathfrak F(1)$
   ([`Foundations.WeakCouplingCoordinate`](../KPZ/Statements/Foundations/WeakCoordinate.lean#L15)).
6. **Paper 2 in units of $R_{\ast}$, and the window.** The cutoff in units of $R_{\ast}=\varepsilon e^{2\pi/v}$ is
   [`Strong.starCutoff`](../KPZ/Defs/Strong/Units.lean#L29). The statements of paper 2 that assume only the condition (2.1) on $(\varepsilon,v)$, or its
   half (2.2), are formalized in that form ([`TwoSidedWindow`](../KPZ/Statements/Window.lean#L47), [`Window`](../KPZ/Statements/Window.lean#L32)). The statements outside the
   namespace `KPZ.Strong` assume at most this condition, and those on strong limits are stated for limits along
   parameters in the window ([`IsStrongLimit`](../KPZ/Statements/Sec11/Limit.lean#L71)).
   In units of $R_{\ast}$ the window holds with $V'=\max(V,1)$ ([`Strong.StarWindow`](../KPZ/Statements/Strong/Units.lean#L27)), and every strong limit of paper 2 is
   such a limit ([`Strong.isStrongLimit_of_star`](../KPZ/Proofs/Strong/TheoremC.lean#L34)). Where paper 2 states a result in units of $R_{\ast}$ for $0\lt v\le V$,
   the printed form is a separate statement, derived from the window form. Lemmas 5.13, 5.16 and 5.18, which paper 2
   states in its standing setting, are formalized for all parameters in the window only.
7. **Measurements in paper 2.** At a radius $R$ (in units of $R_{\ast}$) the measurements of Definition 1.2 are computed,
   as in paper 1, in units of $R$: cutoff $e^{-2\pi/v}/R$, side $L/R$. The size $A(T)$ of Definition 1.1 is computed
   on the plane ([`Strong.size`](../KPZ/Defs/Strong/Units.lean#L51)), and $\mathcal r(T)=\sqrt{TA(T)}$ is written out. Corollary 1.3 is stated in the
   original units, with $R_{\ast}$ given by [`Strong.starRadius`](../KPZ/Defs/Strong/Units.lean#L36).

## The noise

8. **Which white noise.** The results of paper 2 whose quantities depend only on the law of the noise are stated
   for an arbitrary white noise on the plane, on an arbitrary probability space ([`IsWhiteNoise`](../KPZ/Defs/Noise.lean#L54)): Theorem A,
   Corollary 5.22, Corollary 7.3 (also in its window form), and the size $A(T)$ in Theorem B, Corollary 1.3 and
   Proposition 7.10. These quantities do not depend on the noise chosen ([`Strong.size_congr`](../KPZ/Proofs/Strong/Size.lean#L161),
   [`Strong.velocity_congr`](../KPZ/Proofs/Strong/Size.lean#L129)). All the other statements with a noise, among them all the statements of paper 1 and the
   noise on the torus in the measurements of paper 2, take a regular white noise ([`IsRegularWhiteNoise`](../KPZ/Defs/Noise.lean#L131)): a white
   noise $\xi$ such that $\xi(g_a)$ depends continuously on $a$ for smooth families $g_a$ of test functions. Every white
   noise has such a version ([`Foundations.regularVersion`](../KPZ/Proofs/Foundations/Noise/RegularVersion.lean#L20)), and
   the solution, which is defined for each realization of the noise by the Feynman–Kac formula, needs it. The papers
   use versions which are measurable in all variables; for end points which depend on the noise this would not
   determine the mass.

## The measurements

9. **One observation time.** Papers 1 and 2 observe $V_R$ and $Q_R$ at the single time $R^2$, and define
   $g_R=Q_R/N_R^3$ without a factor $2\pi$. The Lean defines the measurements more generally, for every law $\nu$ of
   observation times in $(0,T]$
   ([`Observation.IsObservationLaw`](../KPZ/Defs/Observation/Measurements.lean#L36), [`Observation.pointVariance`](../KPZ/Defs/Observation/Measurements.lean#L54), [`Observation.measuredNoise`](../KPZ/Defs/Observation/Measurements.lean#L61),
   [`Observation.measuredCoupling`](../KPZ/Defs/Observation/Measurements.lean#L68), the last with a factor $2\pi$). Those of papers 1 and 2
   ([`Weak.pointVariance`](../KPZ/Defs/Observation/Weak.lean#L38), [`Weak.measuredNoise`](../KPZ/Defs/Observation/Weak.lean#L46), [`Weak.measuredCoupling`](../KPZ/Defs/Observation/Weak.lean#L52)) are the case of the point mass at $1$
   ([`Weak.pointVariance_eq_dirac`](../KPZ/Proofs/Observation/Law.lean#L145), [`Weak.measuredNoise_eq_dirac`](../KPZ/Proofs/Observation/Law.lean#L151)), with $g_R=2\pi$ times the coupling of that case
   ([`Weak.measuredCoupling_eq`](../KPZ/Proofs/Observation/Law.lean#L157)). Propositions 6.14 and 6.16 of paper 1, and Lemma 6.15, Lemma 7.4 (the existence of
   the limit) and Proposition 7.5, are also proved for every law $\nu$ of observation times
   ([`Observation.ScalarMeasurementsExpansion`](../KPZ/Statements/Weak/Observation.lean#L78), [`Observation.WeakRadiusMeasurements`](../KPZ/Statements/Weak/Observation.lean#L83),
   [`Observation.MatrixEntriesExpansion`](../KPZ/Statements/Weak/DynamicObservation.lean#L36), [`Observation.SkewNormalizationExists`](../KPZ/Statements/Weak/DynamicObservation.lean#L65),
   [`Observation.WeakDirectionalMeasurements`](../KPZ/Statements/Weak/DynamicObservation.lean#L74)).
10. **The second coupling of paper 1** (Section 3.2). The tests are $\int(g/p_1) dm_1$ with periodized numerators.
    The library defines these tests for every admissible bump $\psi$, with the test function $-\Delta(\psi\ast \psi)$; the
    test function $f=-\Delta\rho_{1/4}$ of paper 1 is the case $\psi=\eta_{1/4}$, since $\eta_{1/4}\ast \eta_{1/4}=\rho_{1/4}$
    ([`Weak.TestBump`](../KPZ/Statements/Weak/Lemmas/TestBump.lean#L30)). The rate $\mathcal R(N)$ is
    defined by its value $2(1-\mathcal C(N\tau)/\mathcal C(0))$, and the numerator of $\mathcal R(1)$ in $\tilde Q_R$
    by its value; Lemma 7.3 ([`Weak.LinearTest`](../KPZ/Statements/Weak/DynamicLinear.lean#L40)) proves that these are the quantities of the linear equation. The rate
    $\tilde N_R$ is given by a property ([`Weak.IsDynamicRate`](../KPZ/Defs/Observation/DynamicWeak.lean#L101)), and Theorem B says that exactly one number has it.
    The number $s(\varepsilon,L)$ is given by a property ([`Weak.IsAsymmetryLimit`](../KPZ/Defs/Observation/DynamicWeak.lean#L108)): it is the limit of
    $\mathcal A/v^2$ as $v\to0$ along every family of stationary laws, for every noise.
11. **Strong measurements for other laws of times.** Proposition 7.10 and Lemma 7.11 of paper 2 are also proved for
    every law of observation times with an atom of mass at least $a_0\gt 0$ at the time $1$
    ([`Strong.LargeRadiiAt`](../KPZ/Statements/Strong/MeasurementsObservation.lean#L34), [`Strong.RadiiOfOrderOneAt`](../KPZ/Statements/Strong/MeasurementsObservation.lean#L56)). They are not
    claimed for every law: the lower bound of Proposition 7.9 is available only at the end time.

## Main results

12. **Paper 1, Theorem A** ([`Weak.TheoremA`](../KPZ/Statements/Weak/TheoremA.lean#L43)). The constants depend on the mollifier $\eta$, with $\rho=\eta\ast \eta$.
    In (iii) the measurements at the radii $R_k$ are those of arbitrary stationary laws and noises at these radii, on
    one probability space. The positivity of $g_R$ is part of the conclusion.
13. **Paper 1, Theorem B** ([`Weak.TheoremB`](../KPZ/Statements/Weak/TheoremB.lean#L41)) has the same form, with $\tilde g_R$, whose positivity is part of the
    conclusion. Proposition 7.5 ([`Weak.DynamicMeasurements`](../KPZ/Statements/Weak/Dynamic.lean#L91)) is stated for every time $\tau$ at which the conclusion
    of Lemma 7.4 holds, taken as a hypothesis, with constants depending on $\tau$ and on the bounds for
    $s(\varepsilon,L)$. Lemma 7.4 ([`Weak.SkewAtOneTime`](../KPZ/Statements/Weak/Dynamic.lean#L71)) gives such a time, and the proof of Theorem B composes the
    two, as the paper does. In Lemma 6.15 the constants depend on $k$, $\tau$ and $\rho$, as printed; in the form for
    every law of times they are chosen before the law.
14. **Paper 2, Theorem A** ([`Strong.TheoremA`](../KPZ/Statements/Strong/TheoremA.lean#L27)). The exponent is given with $\delta\lt 1/4$ and the constant with
    $C\ge1$, which is no restriction.
15. **Paper 2, Theorem B and Corollary 1.3** ([`Strong.TheoremB`](../KPZ/Statements/Strong/TheoremB.lean#L35), [`Strong.AllScales`](../KPZ/Statements/Strong/MeasurementsAllScales.lean#L37)). *Between* $C^{-1}$ *and* $C$ uses
    one constant, the same as in the condition $L\ge C\mathcal r(R^2)$. In Corollary 1.3 the two conditions on $L$
    are implications, for $R\le R_{\ast}$ and $R\ge R_{\ast}$, and the positivity of $g_R$ is part of the conclusion.
16. **Paper 2, Theorem C** ([`Strong.TheoremC`](../KPZ/Statements/Strong/TheoremC.lean#L57)) is stated for the strong limits in units of $R_{\ast}$ with $v\le V$
    ([`Strong.IsStarStrongLimit`](../KPZ/Statements/Strong/TheoremC.lean#L34)), with the probability bound for every
    $S\ge1$, which contains the printed $S\ge C$. A strong limit is given by a sequence along which the rescaled
    solutions converge in law; that such sequences exist is Theorem 8.1.

## Other statements

17. **Paper 1, the lemmas of Sections 5 and 6 and of Appendix A.**
    - Lemma 5.7 ([`Weak.TwoClosePairs`](../KPZ/Statements/Weak/Lemmas/Contacts.lean#L53)) holds for all constants $a_j\in[\frac14,\frac12]$, as printed. The
      proof reduces it to the two values $\frac14,\frac12$ by a change of variables.
    - In Lemma 6.11 ([`Weak.FunctionsOfIntegrals`](../KPZ/Statements/Weak/Lemmas/Expansion.lean#L110)) the bound on
      $\mathbb E[\Upsilon(Z)^4]$ is stated together with the measurability of $\Upsilon(Z)$.
    - Lemma A.1 ([`Weak.DecayOfCovariance`](../KPZ/Statements/Weak/Lemmas/Decay.lean#L39)) holds for every real $p$. Its proof in Lean
      does not use Lemmas A.4 to A.7: it is the case $C_0=1$ of a decay bound of the library for all parameters in the
      window $\mathfrak F(C_0)$ of no. 5 on a torus of side at least $1$
      ([`BoundedCovarianceDecay`](../KPZ/Statements/Sec10/Decay.lean#L25)), whose proof changes units.
    - Lemma A.2 ([`Weak.FeynmanKac`](../KPZ/Statements/Weak/Lemmas/Decay.lean#L64)) is an identity in $[0,\infty]$, almost surely for each point and simultaneously
      for all periodic initial heights, so it applies to a random initial height whatever its dependence on the
      noise. The Lean solution ([`flow`](../KPZ/Defs/Flow.lean#L65)) is defined by this formula, so the lemma is close to a definition; that it
      solves the equation is Proposition 5.1.
    - Lemmas A.4 to A.7 are proved on every torus of side $L\ge1$, as printed. Their Lean statements are those of
      the corresponding statements of the library for $L\ge8$ (Lemmas 4.3(iii), 4.4, 4.5 and 4.7 of paper 2), with
      $L\ge1$ in place of $L\ge8$. Their proofs are those of these statements, with the bound
      $\sum_mp_{2s}(Lm)\le1/(4\pi s)+C/\sqrt s$ for $s\le1\le L$ of Step 1 of the proof of Lemma A.4 in place of the
      bounds which need $L\ge8$. In detail:
      - Lemma A.4 ([`Weak.TwoPaths`](../KPZ/Statements/Weak/SmallTorus.lean#L67)) is stated for $0\lt t\le1$, as printed, and bounds the two norms
        separately, so that their sum is at most twice the constant times $\ell_t(z)$. The bound of the proof on
        pairs of paths is [`Weak.TwoPathsMargin`](../KPZ/Statements/Weak/SmallTorus.lean#L43).
      - Lemma A.5 ([`Weak.NoiseOneInterval`](../KPZ/Statements/Weak/SmallTorus.lean#L85)) is stated for every interval $[a,b]$ of length at most $4$
        in the time interval of the paths, of which the printed $[0,2]$ is a case. The bound holds conditionally on
        any $\sigma$-field which contains $\omega$ and the noise off $[a,b]$ and is independent of the noise on
        $[a,b]$. The paper assumes only that $\omega$ is independent of the noise on $[0,2]$, and conditions on
        $\omega$; in its applications, $\omega$ is built from the noise outside $[0,2]$.
      - Lemma A.6 ([`Weak.LongHeights`](../KPZ/Statements/Weak/SmallTorus.lean#L118)) is stated for every real $T\ge2$, and includes the bounds
        $-CT\le\mathbb E[\log Z(x,y)]\le0$.
      - The first bound of Lemma A.7 is part of [`Weak.SmoothedHeightGrowth`](../KPZ/Statements/Weak/SmallTorus.lean#L169), for $1\le L\lt \infty$ and
        every $p\gt 0$, with the other bounds of Lemma 4.7 of paper 2; its proof uses the removal of the
        noise at a stationary start ([`Weak.StationaryRemoval`](../KPZ/Statements/Weak/SmallTorus.lean#L136)). The second bound, on the tails of
        $m_s$, is [`Weak.InputTail`](../KPZ/Statements/Weak/InputTail.lean#L38), with the constants and ranges
        as printed. The expectation is taken over the stationary law of $H_0$, on which the quantity depends only,
        so the statement has no noise; the integral is in $[0,\infty]$, so no measurability is presupposed.
18. **Paper 1, Remark 6.7, by another route in its first step.**
    - The statement ([`Weak.TwoPoints`](../KPZ/Statements/Weak/TwoPoints.lean#L77)) is the claim of the example "two positions" of
      Section 6.2, which the remark proves: the limit of the coefficient of order one of $\mathbb E[m_1^{\otimes2}]$ is
      the measure with density $p_1(y)p_1(z)a(y,z)$, with $a$ given by (e.ex.a)
      ([`Weak.twoPointsLimit`](../KPZ/Statements/Weak/TwoPoints.lean#L56)), and this density is integrable. Since the coefficients of an
      expansion are unique (Section 6.2), the statement is made for every expansion of order $k\ge1$ of
      $\mathbb E[m_1^{\otimes2}]$ in the form of Proposition 6.6. The display after "So" in the example follows from it
      and Proposition 6.6. The other assertions of the example ($\int a p_1\otimes p_1=0$, the behaviour of $a$ near
      the diagonal) are not stated. Nothing else in paper 1 uses the remark.
    - It is proved ([`Weak.twoPoints`](../KPZ/Proofs/Weak/TwoPoints/Main.lean#L20)) in two steps
      ([`Weak.twoPoints_of_steps`](../KPZ/Proofs/Weak/TwoPoints.lean#L22)). Step 1
      ([`Weak.TwoPoints.FixedCutoff`](../KPZ/Statements/Weak/TwoPointsSteps.lean#L67), proved by
      [`Weak.twoPoints_fixedCutoff`](../KPZ/Proofs/Weak/TwoPoints/FixedCutoff.lean#L83)): at fixed $\varepsilon$ and $L$, the coefficient
      of order one is the measure on the fundamental square with density $p^L_1(y)p^L_1(z)a_{\varepsilon,L}(y,z)$,
      where $a_{\varepsilon,L}$ is (e.ex.a) with the heat kernels periodized and smoothed by $\rho_\varepsilon$.
      Step 2 ([`Weak.TwoPoints.Limit`](../KPZ/Statements/Weak/TwoPointsSteps.lean#L83), proved by
      [`Weak.twoPoints_limit`](../KPZ/Proofs/Weak/TwoPoints/Limit.lean#L247)): these measures converge to the measure with
      density $p_1(y)p_1(z)a(y,z)$ against bounded continuous tests, as $\varepsilon\to0$ and $L\to\infty$. The
      density is integrable ([`Weak.TwoPoints.integrable_twoPointsDensity`](../KPZ/Proofs/Weak/TwoPoints/Density.lean#L199)).
    - **Step 1 is not the route of the paper.** The remark computes the limit on the plane directly, from the
      recursion of the proof of Proposition 6.6 with one insertion of the profile in one step and
      with the strengths $\gamma_q=u+O(u^2)$, and lets the number of steps tend to infinity; it does not identify the coefficient at
      fixed $\varepsilon$ and $L$. Step 1 does, by an argument which is not in the paper: by Lemma 7.1 the centred
      stationary height is $\sqrt v$ times the stationary linear field plus $O(v)$, and a Taylor expansion of
      $m_1(y)m_1(z)$ to second order in the height gives the covariance of the linear field, in the combination of
      the four kernels of (e.ex.a). By the uniqueness of the coefficients, the coefficient at fixed $\varepsilon$ and
      $L$ which the paper's recursion gives is the same. Step 2 is the counterpart of the last sentences of the
      remark, done on the torus; it claims only convergence against bounded continuous tests,
      which suffices to identify the limit. The paper has $a_N\to a$ in $L^1(p_1\otimes p_1)$.
19. **Paper 2, Lemma 4.3 at all times.** The proof of Lemma 4.3(ii) gives the norm at most $e^{C t}$ at every time
    $t\gt 0$, not only $t\le4$. This is stated as well ([`Strong.SemigroupAllTimes`](../KPZ/Statements/Strong/Semigroup.lean#L36)).
20. **Paper 2, results stated in two layers.** Five results of paper 2 consist of a statement of the library, which
    holds for all parameters in the window, and a clause which that statement does not have. Paper 2's forms, with the
    clause, are separate statements:
    - Lemma 6.2: the bound $\Vert\log\Xi_j\Vert_p\le C(p)$ ([`Strong.IntervalTiltRatio`](../KPZ/Statements/Strong/Clauses/Tilt.lean#L47), with
      $\log\Xi_j$ = [`Strong.removalLogRatio`](../KPZ/Statements/Strong/Clauses/Tilt.lean#L32); all clauses: [`Strong.IntervalTiltPaper`](../KPZ/Statements/Strong/Clauses/Tilt.lean#L68));
    - Lemma 8.2: the weight $\delta/3$ in (i), and the bound on $\Vert N_T\Vert_p$ in (ii), where the statement of
      the library ([`scaled_kernel_estimates`](../KPZ/Statements/Sec11/Kernels.lean#L26)) has only boundedness in
      probability ([`Strong.RescaledKernelsWindow`](../KPZ/Statements/Strong/Clauses/KernelsWindow.lean#L41)). In the paper
      $\delta$ is the exponent of Theorem A, and the growth bounds of Theorem A hold with $c_{\ast}=1/2-\delta$. The Lean
      statement is for parameters in a window: it produces exponents $0\lt \delta\le c_{\ast}\lt 1/2$ with the growth bounds of
      Theorem A before the clauses (i) to (iii). The form
      [`Strong.RescaledKernels`](../KPZ/Statements/Strong/Clauses/Kernels.lean#L46) takes these growth bounds as a
      hypothesis;
    - Lemma 9.4: the level in $[z_0,z_0^8]$ instead of $[z_0,z_0^C]$, for every weight $\alpha\gt 0$
      ([`Strong.MeetingInterval`](../KPZ/Statements/Strong/Clauses/Meeting.lean#L58));
    - Lemma 10.4: the expression in the limit equals $h_t(x)$ for all large $T$, at each point and uniformly on
      compact sets ([`Strong.FlatStart`](../KPZ/Statements/Strong/Clauses/Flat.lean#L58));
    - Proposition 10.6: the right side is nonnegative, and $h_t(y)-h_s(x)-\mathcal L_{s,t}(x,y)$ vanishes exactly at
      the maximisers ([`Strong.Derivative`](../KPZ/Statements/Strong/Clauses/Derivative.lean#L96), [`Strong.DerivativeRateVanishes`](../KPZ/Statements/Strong/Clauses/Derivative.lean#L30)).
21. **Paper 2, other results stated in the namespace `KPZ.Strong`.**
    - Lemma 10.3 ([`Strong.AttractionOnLargeEvent`](../KPZ/Statements/Strong/Lemmas/Families.lean#L56)) is in the one-case form of paper 2. The large event is one of a
      monotone family of events whose complements have probability at most $CS^{-c}$; on it every admissible initial
      height is attracted for all $T\ge S$.
    - Corollary 10.5 ([`Strong.EverySlope`](../KPZ/Statements/Strong/Lemmas/Slopes.lean#L73)) adds the probability bound for every slope, with constants chosen for each
      compact set before the strong limit, and states *the law of* $\mathcal L$ *determines that of*
      $(\mathcal L,h^e)$ as in its proof: by one measurable map, the same for all strong limits.
    - Corollary 5.22 ([`Strong.NegativeVelocity`](../KPZ/Statements/Strong/Velocity.lean#L51)) includes the existence of the limit $\mathbb E[G_T]/T\to\gamma$.
    - Corollary 7.3 ([`Strong.BoxPlane`](../KPZ/Statements/Strong/BoxPlane.lean#L122)): the supremum is taken in $[0,\infty]$ and the conclusion includes that it is
      in $L^p$. The window form ([`Strong.BoxPlaneWindow`](../KPZ/Statements/Strong/BoxPlane.lean#L97)) holds at every start time. The coupling of torus and plane
      in the proof is stated for every set of active times ([`Strong.TorusPlaneL1`](../KPZ/Statements/Strong/BoxPlane.lean#L49)), with convergence in probability of
      the heights ([`Strong.TorusPlaneGain`](../KPZ/Statements/Strong/BoxPlane.lean#L73)).
    - Lemma 6.4 ([`Strong.GradualTranslation`](../KPZ/Statements/Strong/Lemmas/Gradual.lean#L54)): the square integrability of the displacement of the path is a
      hypothesis, the form in which the paper uses the lemma, and the integrability of the squared difference is part
      of the conclusion.
22. **Constants and the mollifier.** Where the papers say that constants depend only on $\rho=\eta\ast \eta$, the Lean
    chooses them after the mollifier $\eta$. The laws in question depend on $\eta$ only through $\rho$, but this is
    not a statement in Lean.

## Definitions and conventions shared by both papers

23. **The solution.** [`flow`](../KPZ/Defs/Flow.lean#L65) is defined by the Feynman–Kac formula, for each
    realization of the noise. The noise is additive and smooth in space, so the equation integrated in time
    ([`IsKPZSolution`](../KPZ/Defs/Flow.lean#L103)) needs no stochastic integral. That `flow` solves it, and that
    the solution is unique, is the first part of Proposition 5.1 of paper 1.
24. **The stationary law.** The theorems hold for every law with the property
    [`IsStationaryLaw`](../KPZ/Defs/StationaryLaw.lean#L43). That there is exactly one, modulo constants, is the
    second part of Proposition 5.1 of paper 1.
25. **Values outside the domain.** In Lean a function has a value everywhere.
    [`smoothedHeight`](../KPZ/Defs/Growth.lean#L39) and [`maximiser`](../KPZ/Defs/ValueAlong.lean#L38) have a
    value without meaning at heights for which the integral of $p_s(x-\cdot)e^{H}$ is infinite. The theorems evaluate
    them, almost surely, only where it is finite.
26. **The problem for two particles.** The coupling $u_R$ of (e.disk) in paper 1 is defined in Lean, in units of $R$,
    with an infimum over $1+C_c^\infty(B_1)$ ([`referenceCoupling`](../KPZ/Defs/Disk.lean#L51)). That this is the
    minimum over $1+H^1_0(B_1)$ is [`diskInfimum`](../KPZ/Proofs/Foundations/DiskInfimum.lean#L122), with
    $H^1_0$ the closure of $C_c^\infty$.
27. **Kernels with both ends fixed.** The logarithm of the kernel $K^I_{s,t}(x,y)$ of paper 2 (Section 2.2) is, in
    Lean, the logarithm of the Feynman–Kac mass on the event where this mass is finite for all end points, and zero on
    the complement, which is a null set. This gives the continuous version which the paper uses.
28. **The velocity** $\gamma$ is the limit of $\mathbb E[G_t]/t$ if it exists. That it exists is Lemma 5.2 of paper 2.
29. **Probability spaces.** The sample space is any set in `Type`, the lowest universe of Lean, which contains all the
    usual spaces. A bound for a conditional expectation of a variable which may be infinite is stated as a bound for its
    integral over each event of the $\sigma$-field.
30. **Section 4 of paper 2: tori and active sets.** Many of its lemmas need only $\varepsilon\le L$ instead of $L\ge8$.
    The sets of times at which the noise acts are bounded measurable sets in place of finite unions of bounded
    intervals, and the bounds for masses hold for general laws on paths, not only for mixtures of Brownian bridges.
31. **Medians and normal scores** (paper 2, Sections 4 and 5). A bound for the median is stated for every median. The
    concavity of $\mathcal N^{-1}$ of a distribution function $P$ is stated as $P=\mathcal N\circ g$ with $g$ concave.
32. **Integrability** of the variables whose means are bounded is part of the conclusions, where the papers leave it
    tacit.
33. **Paper 2, Theorem 8.1** is proved in two parts, as in the paper. The maximization at all times uses Lemma 8.5,
    whose proof uses the one at fixed times:
    [`strong_limit_exists_and_fixed_time_properties_holds`](../KPZ/Proofs/Closed/StrongLimitExistsAndFixedTimePropertiesHolds.lean#L17)
    and [`strong_limit_max_composition_all_times_holds`](../KPZ/Proofs/Closed/StrongLimitMaxCompositionAllTimesHolds.lean#L18).
34. **The Helffer–Sjöstrand equations of paper 1**, (e.HS) and the equation (e.HS.source) for $m_s$
    ([`FieldAtFixedParameters.partEquation`](../KPZ/Statements/Sec05/HelfferSjostrand.lean#L60),
    [`MaximiserEquation`](../KPZ/Statements/Sec05/HelfferSjostrand.lean#L86)), are stated against a smooth
    periodic test function. The derivative $n_t$ is a continuous linear functional on $C(\mathbb T_L)$ with the
    supremum norm ([`fieldDeriv`](../KPZ/Defs/HelfferSjostrand.lean#L75)), which is the same as a finite signed
    measure. The value of the generator at a height is a limit
    ([`HasGenerator`](../KPZ/Defs/HelfferSjostrand.lean#L92)), whose existence is part of the conclusion.
35. **No stochastic integrals.** Where paper 1 uses Itô's formula in Section 5, the Lean proofs use one identity
    ([`interpolation`](../KPZ/Proofs/Foundations/Flow/InterpolationMain.lean#L31)). It writes the expectation of a
    function of the masses at a time $T$ as its value at time zero plus the integral of a drift. The proof of (e.HS)
    uses a formula of the same kind for finitely many coordinates
    ([`itoMean`](../KPZ/Proofs/Sec05/HelfferSjostrand/Ito.lean#L319)).
36. **The conditional variance** (e.HS.energy) of paper 1. The paper derives it from Itô's formula for the martingale
    $\mathbb E[\Phi(H_t)\mid H_r]$. The Lean proof ([`partEnergy`](../KPZ/Proofs/Closed/PartEnergy.lean#L17)) shows
    that the second moment of the martingale $\mathbb E[\Phi(H_t)\mid\mathcal F_s]$, with $\mathcal F_s$ the
    $\sigma$-field of the noise before $s$, is continuous in $s$ with right derivative
    $\mathbb E[\vert n_{t-s}(H_s)\vert_w^2]$.
