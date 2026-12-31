# Differences from the third paper, in detail

[The Lean library](../README.md) · [Summary](differences.md) · [First two papers](differences-weak-strong.md)

This is the complete list for the [paper on the critical stochastic heat flow](../../paper-shf/KPZ-SHF.pdf), called paper 3; papers 1 and 2 are the papers on [weak](../../paper-weak/KPZ-weak.pdf) and [strong](../../paper-strong/KPZ-strong.pdf) coupling. All names are in the namespace `KPZ.SHF`. The first section has what is not formalized, or only in part. The second explains the main difference: the theorems are stated for every limit point of the mollified flows. In all other entries the formal statement is equivalent to the printed one, or stronger, or it is a choice which is explained.

## Assertions which are not formalized, or only in part

1. **Statements with Tsai's facts.** The paper uses four facts of Tsai about SHF($\theta$), (T1)–(T4) of its
   Section 2.2. The Lean proves what replaces (T2)–(T4) for limit points (no. 6), and does not assume the uniqueness of
   the law (T1). The assertions which need it are proved under the explicit hypothesis
   [`TsaiFacts`](../KPZ/Statements/SHF/Tsai.lean#L46) $\theta$: any two $\theta$-limit points, for any two mollifiers,
   have the same finite-dimensional laws. It is a hypothesis of each theorem, never an axiom, and it is not proved in
   Lean: it follows from Tsai's Theorem 1.3 and Proposition 1.5, with his scaling (Corollary 1.6), since a
   $\theta$-limit point is the dilation of a reference limit point. These assertions are:
   - Theorem D, $\gamma_0$ *does not depend on the mollifier* ([`Tsai.mollifierIndependence`](../KPZ/Statements/SHF/Tsai.lean#L90));
   - Theorem D(a), the exchange of limits (e.D.exchange) as $v\to0$ ([`Tsai.exchange`](../KPZ/Statements/SHF/Tsai.lean#L78));
   - Theorem 6.3(c) as $v\to0$, equivalently $\lim_{v\to0}\gamma(v)=\gamma_0e^{-c_\rho}$
     ([`Tsai.velocityLimit`](../KPZ/Statements/SHF/Tsai.lean#L65));
   - Theorem C(a), $A_\theta(1)$ *is a function of* $\theta$ ([`Tsai.sizeFunction`](../KPZ/Statements/SHF/Tsai.lean#L103));
   - the convergence of the kernels along a whole sequence of the critical window ([`Tsai.convergence`](../KPZ/Statements/SHF/Tsai.lean#L55)).

   Without Tsai's facts, the Lean has these assertions for one limit point, or along sequences (nos. 7, 14 and 15).
2. **Objects defined outside this formalization.** The paper identifies three objects with objects of other papers.
   These identifications are not formalized, and the statements do not need them.
   - Corollary 1.2 is about the flow $\mathcal Z^\vartheta_t$ of Berger, Caravenna and Turchi. In Lean this flow is
     *defined* by (e.BCT) from a limit point: $\mathcal Z^\vartheta_t(B)=Z^\theta_{0,t/2}(B\times\mathbb R^2)$ with
     $\theta=\vartheta-\gamma_E+\log2$ ([`LargeDisks`](../KPZ/Statements/SHF/FreeEnergy.lean#L87)). That it is their
     flow needs Tsai's uniqueness and their characterization.
   - The polymer of Theorem E is not defined from the path measure of Clark and Mian, and (CM1)–(CM3) are not assumed
     (no. 16).
   - The closing sentence of Theorem F, that every limit has the properties of Theorems 8.1 and C of paper 2, is not
     restated. The limits of Theorem F are strong limits in the sense of
     [`IsStrongLimit`](../KPZ/Statements/Sec11/Limit.lean#L71), with the constant one. This class is a little larger
     than the one in Theorem C of paper 2. The library proves the results of these theorems for the larger class
     ([correspondence-strong.md](correspondence-strong.md)).
3. **Remark 5.4** is not formalized. It describes the second coupling of paper 1 on the limit measure, and says
   "We do not prove this". No result of the paper uses it.
4. **Proposition 2.4, last sentence.** "The statements (iii)–(vi) hold for the equation on the plane in units of $R_{\ast}$,
   with $A_v$, $\mathfrak r_v$ and $\gamma(v)$, uniformly in $0\lt v\le1$." These are results of paper 2 (Theorem A,
   Lemma 4.1, Corollaries 5.21 and 7.3), which have their own Lean statements
   ([correspondence-strong.md](correspondence-strong.md)); they are not restated, and the proofs which need them, such
   as that of Lemma 6.2, cite them directly.
5. **Intermediate objects of Section 4.** The kernels $\mathcal Z^{\mathrm{pl}}$ of a plane noise coupled with the noise
   of the torus, (O3), and their convergence as a process are used only inside the proofs of Proposition 4.1 and
   Lemma 4.5, and are not stated. Proposition 4.1(iii) and Lemma 4.5 are stated with the kernels of the tori, which are
   equivalent for tests of compact support by (e.coupling). Part (ii) of Lemma 4.5 is part of its proof.

## The limit-point route

6. **Limit points in place of SHF($\theta$).** The flow of the theorems is a limit point. A reference limit point
   ([`IsRefLimitPoint`](../KPZ/Defs/SHF/LimitPoint.lean#L88)) is a random flow which is the limit in law of the
   kernels of the plane in units of $R_{\ast}$ (smoothing length $e^{-2\pi/v}$) along some strengths $v_k\to0$; a
   $\theta$-limit point ([`IsLimitPoint`](../KPZ/Defs/SHF/LimitPoint.lean#L95)) is its dilation by $R_{\ast}(\theta)$, which
   is the scaling (e.reduce). In place of Tsai's facts, the Lean proves for every limit point:
   - existence: every sequence $v_k\to0$ has a subsequence along which the kernels converge in law at all real times
     ([`RefLimitExists`](../KPZ/Statements/SHF/Setting.lean#L97)), and the limits along every sequence of the
     critical window are $\theta$-limit points ([`SeqLimit`](../KPZ/Statements/SHF/Setting.lean#L108)). The proof
     uses the junction estimate, Theorem 3.1, for a modulus of continuity in time which is uniform in $v$;
   - (T3) for limit points: invariance under translations and the reversal of time
     ([`LimitInvariance`](../KPZ/Statements/SHF/Setting.lean#L133)), and the scaling of the classes of limit
     points ([`Scaling.partLimit`](../KPZ/Statements/SHF/Setting.lean#L88));
   - (T4), the mean $p_{t-s}(y-x) dx dy$ ([`LimitMean`](../KPZ/Statements/SHF/Setting.lean#L115)), which is the
     only part of (T4) the paper uses;
   - the independence over disjoint intervals of time and the continuity in probability in the times
     ([`LimitIndependence`](../KPZ/Statements/SHF/Setting.lean#L125), [`LimitContinuity`](../KPZ/Statements/SHF/Setting.lean#L141)).

   Convergence in law of flows is the convergence in law of all finite families of pairings with continuous functions of
   compact support ([`FlowTendsto`](../KPZ/Defs/SHF/Flows.lean#L82)), which for random measures is convergence in law
   for the vague topology.
7. **"As $v\to0$".** Where the paper takes a limit as $v\to0$ of the mollified equation, the Lean takes it along every
   sequence $v_k\to0$ along which the kernels converge to the given reference limit point $Z_0$, with the limit objects
   those of $Z_0$. This is the form of Lemma 2.3, Proposition 2.4(i), (ii), Lemma 7.1, Lemma 7.3(ii), Theorem E(a), the
   exchange of limits of Theorem D(a) ([`TheoremD.partExchange`](../KPZ/Statements/SHF/FreeEnergy.lean#L73)) and
   Theorem 6.3(c) ([`MollifiedFreeEnergy.partAsymptotics`](../KPZ/Statements/SHF/FreeEnergy.lean#L139)). With Tsai's
   facts the kernels converge along the whole sequence ([`Tsai.convergence`](../KPZ/Statements/SHF/Tsai.lean#L55)), and
   the printed forms follow by the usual argument with subsequences; the Lean states this argument only for the free
   energy (no. 1).
8. **The flow itself.** By Tsai's Proposition 1.5 the reference tuning $\varepsilon=e^{-2\pi/v}$, which is his tuning at
   $\theta_{\ast}$, gives SHF($\theta_{\ast}$) in the limit, and by his scaling the dilation by $R_{\ast}(\theta)$ of SHF($\theta_{\ast}$) is
   SHF($\theta$). So every random flow with the law of SHF($\theta$) is a $\theta$-limit point, and the theorems, which
   hold for every limit point, hold for the flow of Tsai. This step is not a statement in Lean, since SHF($\theta$) is not
   defined there.
9. **Constants.** The paper's constants depend only on $\rho$. In Lean they are chosen after the mollifier and before the
   limit point, so that one constant serves every
   limit point. There are two exceptions: in Theorem C(b) two constants do not depend on the mollifier, and in Corollary 1.2
   the constant is chosen after the limit point. "Along every subsequence" is along every strictly
   increasing sequence of indices: for a sequence which does not tend to infinity the limit would be a mollified flow,
   for which the uniform bounds are not claimed.

## Units and observation times

10. **Units.** The length of the equation is $R_{\ast}=\varepsilon e^{2\pi/v}$ ([`lengthOf`](../KPZ/Defs/SHF/Parameters.lean#L59)),
    and that of the flow is $R_{\ast}(\theta)=e^{(\theta_{\ast}-\theta)/2}$ with $\theta_{\ast}=-c_\rho$
    ([`unitLength`](../KPZ/Defs/SHF/Parameters.lean#L51)); a reference limit point is a $\theta_{\ast}$-limit point, with
    $R_{\ast}(\theta_{\ast})=1$. Theorems A–F are stated for every $\theta$, with $R_{\ast}(\theta)^2$ as the smoothing time as printed;
    Theorem B uses the scattering length $\bar R=2e^{-\gamma_E}e^{-\theta/2}=R_{\ast}(\theta)e^{I_\rho}$, as printed
    ([`ScatteringLength`](../KPZ/Statements/SHF/Parameters.lean#L33)). Theorem A takes the data with
    $\varepsilon_ke^{2\pi/v_k}=R_{\ast}(\theta)$ for every $k$ ([`StationarySequence`](../KPZ/Defs/SHF/Stationary.lean#L45)),
    as printed. The paper proves Section 4 at $\theta_{\ast}$, under (e.seq), and reduces the other parameters to it by a
    change of the unit of length. In Lean, Proposition 4.1(iii)–(vii) and Lemmas 4.3 and 4.5 are stated at $\theta_{\ast}$ with
    (e.seq), as printed; Corollary 4.2, Proposition 5.3 and the regularity of Proposition 4.1 are stated at every $\theta$,
    so that the change of unit is part of their proofs. The statements about the mollified equation in Sections 2, 3, 6
    and 7 are in units of $R_{\ast}$ or under the conditions (e.window), (e.window.one), as printed. The change of the unit of
    length is proved for the mollified equation (Lemma 2.1, [`Units.partMass`](../KPZ/Statements/SHF/Setting.lean#L45))
    and for flows (Lemma 2.2, [`Scaling.partKernel`](../KPZ/Statements/SHF/Setting.lean#L76)).
11. **One observation time.** The measurements of Definition 1.1 observe the evolution at the single time $T=R^2$, and
    $g_R=\mathcal Q_R/\mathcal N_R^3$, as printed. In Theorem B(i) and Proposition 5.3 they are compared with "the
    measurements of [papers 1 and 2]". In Lean these are the measurements of papers 1 and 2, which are the same functions
    ([`spread`](../KPZ/Defs/Measurements.lean#L41), [`Weak.pointVariance`](../KPZ/Defs/Observation/Weak.lean#L38),
    [`Weak.measuredNoise`](../KPZ/Defs/Observation/Weak.lean#L46), [`Weak.measuredCoupling`](../KPZ/Defs/Observation/Weak.lean#L52)):
    one observation time, no factor $2\pi$, in units of $R$ (cutoff $\varepsilon_k/R$, side $L_k/R$). The Lean also
    defines measurements averaged over a law of observation times; those of papers 1 and 2 are the case of the point
    mass at $1$ ([differences-weak-strong.md](differences-weak-strong.md), no. 9).

## Main results

12. **Theorem A** ([`TheoremA`](../KPZ/Statements/SHF/Stationary.lean#L97)).
    - "Along every subsequence along which they converge there are …" is: every subsequence has a further subsequence
      along which there are limit data. Without the uniqueness of the flow the kernels need not converge along the given
      subsequence. When the laws of $\nu^{(k)}_0$ converge along it, the limit law of $\nu_0$ is that limit; the
      convergence (iii) at the times $t\gt 0$ is claimed along the further subsequence.
    - The flow is a $\theta$-limit point, independent of $\nu_0$ as a whole.
    - Part (i) also contains the second limit $\nu_s\bullet_\varsigma Z_{s,t}\to\nu_t$ of Proposition 4.1(iv), which
      is stronger than the printed theorem and is proved.
    - The measurable map $\Psi_t$ is an evolution map ([`IsEvolutionMap`](../KPZ/Defs/SHF/Stationary.lean#L128)):
      measurable, and a function of the flow during $(0,t]$; $\nu_t=\Psi_t(\nu_0,Z)$ almost surely.
    - Tightness for the vague topology is the tightness of the masses of compact sets, which is equivalent.
    - The eight isometries are the linear isometries which map $\mathbb Z^2$ into itself.
    - The last sentence, the regularity, is a separate statement
      ([`Stationary.partRegularity`](../KPZ/Statements/SHF/Stationary.lean#L128)) for all limit data of Theorem A,
      with constants depending on $\rho$ and $\theta$. The bounds are on sets $b\in[B^{-1},B]$, which are not invariant
      under a change of the unit, so the dependence on $\theta$ is natural.
13. **Definition 1.1 and Theorem B** ([`TheoremB`](../KPZ/Statements/SHF/Coupling.lean#L145)).
    - The theorem, and Proposition 5.3 ([`MeasurementLimits`](../KPZ/Statements/SHF/Coupling.lean#L112)), are
      stated for the limit data of two futures, the hypothesis
      [`TwoFutureConclusions`](../KPZ/Statements/SHF/Stationary.lean#L157): the conclusions of Theorem A for
      $(\nu^1,Z^1)$, two futures $\nu^i_t=\Psi_t(\nu_0,Z^i)$ of the same $\nu_0$ by independent flows, and the joint
      convergence of the two futures of the mollified equation. In the paper they are about $(\nu_t)$ *as in Theorem A*,
      with the two futures of Definition 1.1. Theorem A alone does not provide such data, since the second future must
      converge jointly with the first; Corollary 4.2 ([`TwoFutures`](../KPZ/Statements/SHF/Stationary.lean#L175),
      proved as [`twoFutures`](../KPZ/Proofs/SHF/TwoFutures.lean#L31)) does, along a further subsequence of every
      subsequence of every two-future sequence. Two-future sequences, two independent noises on each torus with the
      stationary solution of the first, exist at every length, so the hypothesis is met at every $\theta$
      ([`theoremB_hypotheses`](../KPZ/Proofs/SHF/Main/TheoremBData.lean#L79)).
    - The theorem holds for every $\theta$ and every such limit data, along every strictly increasing sequence of
      indices, with $u_\star,\mathfrak c_0,\mathfrak c_1,C$ chosen after the mollifier only.
    - $\mathcal N_R$ is defined in $[0,\infty]$ ([`limitSpreadENN`](../KPZ/Defs/SHF/Measurements.lean#L46)), and the
      theorem says that it is finite, and that the products in $\kappa_T$ and the function $\kappa_T$ are integrable.
    - The convergence of (i) ([`MeasurementsConverge`](../KPZ/Statements/SHF/Coupling.lean#L78)) holds for every
      choice of the stationary laws `μ k` at the parameters $(\varepsilon_k/R,v_k,L_k/R)$ and of the noises of the tori,
      since the measurements depend only on their laws. It asks for a stationary law at every $k$. The existence of the
      stationary law is proved for $\varepsilon\le L$; for a sequence with $\varepsilon_k\gt L_k$ at some of the (finitely
      many) first indices the clause could say nothing. Every sequence can be shortened to avoid this.
    - In (iv), $(x)_+$ is $\max(x,0)$.
14. **Theorem C** ([`TheoremC`](../KPZ/Statements/SHF/Fluctuations.lean#L124)).
    - The "absolute constants" of the tails in (b) are chosen before the mollifier; the other constants depend on it.
    - The second sentence of (a), the comparison of $A_\theta(1)$ and $A_{\theta'}(1)$, is stated for the flows of all
      parameters read from one reference limit point $Z_0$, `dilate (unitLength η θ) Z₀`. Without Tsai's uniqueness, two
      parameters can be compared only within one such family. That $A_\theta(1)$ is a function of $\theta$ is
      [`Tsai.sizeFunction`](../KPZ/Statements/SHF/Tsai.lean#L103) (no. 1).
    - *For every interval* $J$ is for every closed interval; the independent exponential variable is the second
      coordinate of $\Omega\times\mathbb R$ under the product of the law with the exponential law of mean one.
    - The bound on $\Vert\sup_{x,y}\dots\Vert_p$ is written with a random variable which dominates the supremum. The
      two forms are equivalent.
    - In (e), $B_d$ is the closed disk.
    - $\gamma_0$ in (b), (d), (e) is the number [`gammaZero`](../KPZ/Defs/SHF/Kernels.lean#L87) read from the given
      limit point.
15. **Theorem D and Corollary 1.2** ([`TheoremD`](../KPZ/Statements/SHF/FreeEnergy.lean#L39),
    [`LargeDisks`](../KPZ/Statements/SHF/FreeEnergy.lean#L87)).
    - $\gamma_0$ *is well defined and negative* is: for every reference limit point $Z_0$, the limit which defines
      $\gamma_0$ exists (part (a)), it is negative, and it is the same number when read at any $\theta$ from the flow of
      parameter $\theta$ given by $Z_0$. That it is the same for all limit points and all mollifiers is proved with
      Tsai's facts (no. 1).
    - The exchange of limits (e.D.exchange) is proved along sequences (no. 7), and as $v\to0$ with Tsai's facts.
    - In Corollary 1.2, $c_\#$ is computed from $\gamma_0$ of the given limit point, and the constant $C$ is chosen after
      it. The flow of Berger, Caravenna and Turchi is defined by (e.BCT) (no. 2).
16. **The polymer and Theorem E** ([`PolymerExists`](../KPZ/Statements/SHF/Polymer.lean#L39),
    [`TheoremE.partLimit`](../KPZ/Statements/SHF/Polymer.lean#L82), [`TheoremE`](../KPZ/Statements/SHF/Polymer.lean#L103)).
    - The paper defines the polymer (e.polymer) from the path measure of Clark and Mian, using (CM1)–(CM3). The Lean
      defines it from the limit point by its finite-dimensional integrals ([`IsPolymerOf`](../KPZ/Defs/SHF/Polymer.lean#L77)):
      a measurable random probability measure on $C([b,T-b],\mathbb R^2)$ whose integrals of
      $\psi(X_{t_0},\dots,X_{t_m})$ are the limits in probability of $N^\varsigma(\psi)/N^\varsigma(1)$ as
      $\varsigma\to0$. Its existence and almost sure uniqueness are proved for every limit point, $b\gt 0$ and $T\gt 2b$;
      (CM1) is proved for limit points from Corollary 3.5.
    - Theorem E(a) holds along every sequence as in no. 7. The convergence in law is for the Borel sets of the weak
      topology on the probability measures on $C([1,T-1],\mathbb R^2)$, times $\mathbb R$.
    - The polymer of the mollified equation ([`mollifiedPolymer`](../KPZ/Defs/SHF/Polymer.lean#L94)) is the bridge
      reweighted by the noise; where this is not a probability measure, an event of probability zero, the definition
      takes a point mass.
    - Parts (b)–(d) are one statement for every $\theta$; at $\theta_{\ast}$ it is (b) and (c).
17. **Theorem F** ([`TheoremF`](../KPZ/Statements/SHF/StrongLimits.lean#L100)). The subsequence and the strong limit
    depend on the reference limit point. The part with $\mathcal L^{\theta_k}$ uses the same subsequence and the same
    strong limit; the two rescalings differ by $\log T_k/A_{\ast}(T_k)\to0$. The strong limits are those of
    `IsStrongLimit` with the window constant $1$ (no. 2), and the closing sentence is not restated (no. 2).

## Other statements

18. **Section 3.** The setting of a removal is stated as in paper 2. The law of ends is a random probability measure on
    pairs of points (a Markov kernel); $\mathcal F_J$ is replaced by any $\sigma$-algebra which makes the law of ends
    measurable, contains the noise outside $J$ and is independent of the noise during $J$; a conditional bound
    $\mathbb E[Y\mid\mathcal G]\le Z$ is stated as $\int_BY\le\int_BZ$ for every $B\in\mathcal G$. Tori have side
    $L\ge8$ and $\varepsilon\le L$, a convention of paper 2 (Section 4) whose Lemma 4.4 the proofs use; every application
    meets it. The constants are chosen before $\varepsilon$, $v$ and $L$.
    - Theorem 3.1 is stronger in two places: the moments of $\Lambda_J$ are bounded for every $p\gt 0$, and the active set
      is any bounded measurable set.
    - The formula for $\Xi$ in Corollary 3.3(i) is a separate statement ([`Starts.partFormula`](../KPZ/Statements/SHF/JunctionStarts.lean#L60)).
    - Corollary 3.5 is stated squared; $\Delta_0$ is any positive lower bound of the gaps; on the torus $\psi$ need not be
      periodic.
19. **Section 4.**
    - Lemma 4.5 ([`Pieces`](../KPZ/Statements/SHF/Stationary.lean#L284)) assumes (e.hypH) for a set $F\ni s_0$ of
      times, jointly with a further family of random variables, and gives (iii) and (iv) in the same form, so that it can
      be applied again: this gives the joint statements for several expressions and for the second future. The
      tightness in (i) is uniform in the times and the numbers $\varsigma_j$ while $t_\Gamma$ stays in a compact subset
      of $(0,\infty)$, as printed. Part (ii) is not stated (no. 5).
    - Lemma 4.4 ([`Truncation`](../KPZ/Statements/SHF/Stationary.lean#L211)): convergence in law of random measures
      is that of finite families of pairings with continuous functions of compact support, jointly with $Y$.
20. **Section 5.**
    - Lemma 5.1(ii) is for $\varepsilon_k=e^{-2\pi/v_k}$, in units of $R_{\ast}$, and $0\lt R\lt e^{I_\rho}$.
    - Lemma 5.2 is written in units of $R$, in which the measurements and the covariance are unchanged; the fundamental
      square is the open square, which differs from $[-L/2,L/2)^2$ by a null set.
    - Proposition 5.3 ([`MeasurementLimits`](../KPZ/Statements/SHF/Coupling.lean#L112)) is stated at every $\theta$, in
      the form Theorem B uses; the paper states it at $\theta_{\ast}$ with (e.seq). The conditions $v_k\le1$ and $L_k\ge8$ of
      (e.seq) are not assumed: they hold for all large $k$, and every conclusion is about the limit or a limit in $k$.
      The constant is $C(R/R_{\ast}(\theta))$, with $C(r)=C(1)$ for $r\le1$; at $\theta_{\ast}$ this is the printed bound. That
      $F_T(\nu_T,y)$ is square integrable, which the proof says, is part of the statement.
21. **Section 6.**
    - Lemma 6.1: the law of ends is a probability measure on $\mathbb R^2\times\mathbb R^2$, the active set is any finite
      union of bounded intervals, and $J=[a,b]\subseteq[s,t]$ with $J_0$ its middle half.
    - Theorem 6.3(c) holds along sequences (no. 7), and as $v\to0$ with Tsai's facts (no. 1). In (a) the exponent
      $\delta$ of the bound $A_v(S)\le CS^{1/2-\delta}$, for $0\lt v\le V$, is chosen after $V$, which the paper's
      convention on constants allows.
22. **Section 7.**
    - Lemma 7.1 holds along sequences (no. 7), for any number $m+2\ge2$ of times; the paper has $m+1\ge3$.
    - Lemma 7.3(i) ([`TwoApprox.partTorus`](../KPZ/Statements/SHF/StrongLimits.lean#L44)): convergence in probability
      of random elements of a Polish space is written as the convergence in law of the pair (torus, plane) to the pair
      (plane, plane), which is equivalent. The noises of the tori are on the probability space of the plane noise and
      coupled with it: the masses of the paths which stay in $B_{L_j/4}$ agree almost surely. The proof builds such noises
      from the plane noise. The conditions $v\le1$ and $L_j\ge8$ are not in the printed lemma; they are conventions of
      paper 2 and hold where the lemma is used.
    - Lemma 7.4: $\limsup_{T\to\infty}\Vert\Omega^{\ast,T}\Vert_p\le C(p,n)q^2\tau^{\delta/4}$ is written: for every
      $\epsilon\gt 0$ and all large $T$, a random variable which dominates the supremum has $L^p$ norm at most
      $C(p,n)q^2\tau^{\delta/4}+\epsilon$.
