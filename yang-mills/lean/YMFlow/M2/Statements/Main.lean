module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Volume
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M2: Sections 1, 4 (exit), 5 and 12, and the root

The statements of the 20 nodes of these sections and the root, each as
`YMFlow.M2.<Name>.Stmt`, with the clause map in its doc string. Paper references are to
the paper, `<file>.tex:<line>`; `θ` is the two-loop number (`IsTwoLoopNumber`, Target), which
replaces the printed `51/121`.

* **Root.** `YMFlow.M2.Root.Stmt` is the one of Common (target.lean:250) and is not restated here. It is
  composed by `root_of_nodes` (target.lean:596) from `M2.PerturbativeForm` and the statements
  `Exit.Stmt`, `TheoremA.Stmt`, `TheoremB.Stmt`, `TheoremC.Stmt` (its part `RootPart`), `Clock.Stmt` and
  `TheoremF.Stmt` of this file, by application.
* **Modular form**. The constant `C` of c.exit is fixed first; every part is
  stated for every `C_x > 0` and every exit data with the conclusions of c.exit above a floor `β₁`
  (`ModularPartTh`, or `∀ C_x, ∃ C β₁` where a constant must precede `β_**`, `δ`); p.local and `SharedCovExp`
  (x.covexp) have no floor, `∀ C_x, ∃ C` for every exit data.
* **Flows**. Statements reading the numbers `a_{m,h}` quantify over every
  `Fd : PertFlow K q`, with their constants chosen after `Fd`.
* **New definitions** (no counterpart among the definition modules): `cubeRadius` (12:96),
  `xiHeight` (05:247), `IsLeastEnergyField` (01:120-124, 05:136), `expNegInv` (01:23),
  `IsTransferRealisation` (05:271-282). `ZPolyParity` (12:13) is in `Common` (shared with P2,
  P3), and so is `plaqSupport`, the support of `ρ(U(p))` (M2-LATE 1). The file imports OneStep, Contraction
  and OneLoop (the import order); it reads no definition of theirs.
* **Strengthened statements**: the standing `2 ≤ N` in x.xispectral
  and t.xi.transfer, and the restriction `T'` stated to exist; the part `Unique` of p.local; `R` (and the
  constant `c` of (e.lowercorr)) of t.xi.cov and `R` of t.xi.limit before the floor `β₁`; the domains of
  `IsLeastEnergyField` and of `ā_m` in x.fvariance; analyticity and the log domain in l.treepoly; the
  probability, `L^p` and degree clauses of l.backstep. No interface form changed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace YMFlow

namespace M2

/-! ## New definitions -/

section NewDefs

variable {N : ℕ} {ε : ℝ}

/-- **The radius of the cube of Section 12** (12:96, "let $R\coloneqq\lceil(\log\beta_m)^6\rceil$"), for
the flow `F` and the level `m` of Proposition p.local; M1 `Backstep.radiusY` is the same number at the
M1 level `levelM β`. -/
def cubeRadius {K : Construction N ε} (F : Flow K) (m : ℕ) : ℕ := ⌈Real.log (F.βs m) ^ 6⌉₊

/-- **The height `h = Rℓ_M/4`** of the proof of Theorem t.xi (05:241-248: "$y$ be the point
$(R\ell_M/4)\,e_4$", `ℓ_M = b^M`; an integer when `4 ∣ R`); M1 `CondExp.hgt` is the same number at the
M1 level. -/
def xiHeight (K : Construction N ε) (R M : ℕ) : ℕ := R * K.b ^ M / 4

/-- **`𝖷` attains the least energy of `F`** (01:120-124; Lemma l.hs, 02:130-140; 05:136, "the minimum
is attained exactly at the solution"), in the setting of the minimum: `μ` is a law of the subsection s.hs
(`IsHSLaw`, 01:56) and `F ∈ L²(μ)` (02:131, "Let $f\in L^2(\mu)$"; as in `IsCoupledMinimiser`;
M2A7A finding 5); `𝖷 ∈ 𝔡(μ)`, it satisfies the weak constraint `E_μ[F ∂*𝖷] = 1` of `leastEnergy`
(Paper/Defs/HS.lean) for some divergence, and its energy is the least energy. -/
def IsLeastEnergyField {L : ℕ+} (μ : Measure (Field (Torus L) (SU N)))
    (F : Field (Torus L) (SU N) → ℝ) (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop :=
  IsHSLaw μ ∧ MemLp F 2 μ ∧
    InFd μ X ∧ (∃ g, IsDivergence μ X g ∧ ∫ U, F U * g U ∂μ = 1) ∧ hsEnergy μ X = leastEnergy μ F

/-- **`e^{-1/ξ}` for `ξ ∈ [0, ∞]`** (01:23, "$e^{-1/\xi(\beta)}$ is the largest point of the
spectrum"; 05:285-287, "If $\xi(\beta)=0$, then $e^{-s/\xi(\beta)}$ is read as zero"): `1` at `∞`,
`0` at `0`, `exp(-1/ξ)` otherwise. -/
def expNegInv (ξ : ℝ≥0∞) : ℝ := if ξ = ⊤ then 1 else if ξ = 0 then 0 else Real.exp (-1 / ξ.toReal)

/-- **A Hilbert realisation of the transfer operator** (05:271-282; 01:23): a real inner product space
`E`, a map `ι` which is linear on the continuous part `𝒜_c = positiveAlgebra N` of `𝒜₊` (Core
Correlation.lean:91) with `⟨ιΨ, ιΨ'⟩ = E_μ[(ΘΨ)Ψ']` (M1 `Murp.B`, the inner product `⟨·,·⟩_Θ`,
05:277) and dense image (the completion, 05:277-282), and an operator `T` with `T(ιΨ) = ι(θ_{e₄}Ψ)`
(M1 `Murp.theta`, the shift, 05:278). Defined by its property: the paper's Hilbert space is the
completion of `𝒜_c` modulo the null vectors of `⟨·,·⟩_Θ` (bounded measurable functions give the same
completion, 05:280-282), and every two realisations are unitarily equivalent. -/
def IsTransferRealisation (μ : ProbabilityMeasure (Field ℤ (SU N))) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : (Field ℤ (SU N) → ℝ) → E)
    (T : E →L[ℝ] E) : Prop :=
  (∀ Ψ ∈ positiveAlgebra N, ∀ Ψ' ∈ positiveAlgebra N, ∀ c : ℝ,
      ι (Ψ + Ψ') = ι Ψ + ι Ψ' ∧ ι (c • Ψ) = c • ι Ψ ∧ inner ℝ (ι Ψ) (ι Ψ') = Murp.B μ Ψ Ψ') ∧
    Dense (ι '' positiveAlgebra N) ∧ ∀ Ψ ∈ positiveAlgebra N, T (ι Ψ) = ι (Murp.theta Ψ)

end NewDefs

/-! ## Section 4: the coefficients down to the exit radius -/

namespace YFlow

/-- **x.yflow** (04:258-267, running text after (e.ym) 04:252-256). Clause map:
* "There is a constant $C$ which depends only on~$N$" (04:258) → `∃ C`, `0 < C`, after the flow `Fd`
  whose numbers define `y_m` (the numbers `a_{m,1}`, `a_{m,2}` are those of every flow by
  `FlowUnique`, so `C` serves all flows);
* "$y_m$" with "the sequences of Proposition~\ref{p.coefficients}" (04:252-256) → `F.ySeqTh θ Fd.a m`
  (`s'_m` of `θ`);
* "if $U_{m+1}$ is defined and $\beta_m\ge C$" → `F.Def (m + 1)`, `C ≤ F.βs m`, for every flow `F`
  (any `n`, `L`, `β` and history);
* "$\beta_m/2\le y_m\le2\beta_m$" and (e.yflow) (04:259-261) with `θ` for `51/121` → the conclusion.
Differences: `θ` for `51/121`; the constant after `Fd`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ (q : ℕ) (Fd : PertFlow K q), 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → C ≤ F.βs m →
      F.βs m / 2 ≤ F.ySeqTh θ Fd.a m ∧ F.ySeqTh θ Fd.a m ≤ 2 * F.βs m ∧
      |F.ySeqTh θ Fd.a (m + 1) - F.ySeqTh θ Fd.a m + kappa N * Real.log K.b +
          θ * kappa N ^ 2 * Real.log K.b / F.ySeqTh θ Fd.a m| ≤ C / F.ySeqTh θ Fd.a m ^ 2

end YFlow

namespace Exit

/-- **Corollary c.exit** (04:268-278, with Step 2 and (e.hM) of its proof, 04:297-321).
The form of `hX` of `root_of_nodes`. Clause map:
* "There is~$C$, depending only on~$N$" → `∃ C, 0 < C`, before `β_**`;
* "for every~$\beta_{**}$ there are positive constants $\delta$, $L_1$ and~$\bar\beta$" → `∀ βss, ∃ δ j βbar`
  (`L_1 = L_0 b^j`, Core `sideA`; positivity of `δ`, `β̄` in `ExitSettingTh`);
* "$R_e$ … $M$ the largest integer with $\ell_M\le R_e$, $L$ a multiple of~$L_1\ell_M$" (04:272) →
  `IsExitLevelTh θ δ β M` and `Flow.IsAllowed j M` inside `IsExitFlowTh`;
* "$n$ can be chosen, depending only on~$\beta$ and~$N$" → `n = exitStepsTh θ β` (Step 2, 04:302) in
  `IsExitFlowTh`, with `M < n ≤ M + j` and `h₀/2 ≤ β ≤ 2h₀` in `ExitSettingTh` (04:303-305, 04:323-324);
* "$\beta_M\ge\beta_{**}$" and "for all $m\le M+\beta_M/C$, the field $U_m$ is defined and
  (e.clock)" (04:272-276) → the clauses of `ExitAtTh`, (e.clock) for every perturbative flow with
  `q ≥ 2` (the `y_m` of its numbers);
* (e.hM) and `h_M/2 ≤ β_M ≤ 2h_M` (04:316-321, Step 2) → the `hseq` clauses of `ExitAtTh`.
Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ →
    ∃ C : ℝ, 0 < C ∧ ∀ βss : ℝ, ∃ δ : ℝ, ∃ j : ℕ, ∃ βbar : ℝ, K.ExitAtTh θ C βss δ j βbar

end Exit

namespace LocalExp

/-- **The remark after Proposition p.local** (04:345): for a smooth gauge invariant function `F` of the
links of a finite set `X`, the first derivative at the flat field vanishes ("since no nonzero element of
the Lie algebra is invariant under conjugation"), and if the derivatives of orders `1, …, k-1` vanish
there, `D^kF(1)` vanishes when one of its arguments is a gradient. `D^jF(1)` is M1 `derivForm F X j`.
Used by x.covexp (05:23). -/
def Remark (N : ℕ) : Prop :=
  ∀ (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
      derivForm F X 1 = 0 ∧
      ∀ k : ℕ, (∀ i : ℕ, 1 ≤ i → i < k → derivForm F X i = 0) → (derivForm F X k).VanishesOnGrad

/-- **Proposition p.local** (04:330-343), the expansion (e.localexp) in the exit setting of `θ`. Clause map:
* "$F$ a smooth gauge invariant function of finitely many links, $q\ge0$" (04:332) → `∀ q F X`,
  `DependsOn F X`, `IsCk ⊤ F X`, `GaugeInv F`;
* "numbers $f_{m,0},\ldots,f_{m,q}$, which do not depend on $\beta$ and~$L$ and converge" → `∃ f`
  indexed by `m` alone, chosen before the exit data, with limits for `i ≤ q`;
* "$f_{m,0}=F(1)$" (04:337) → `f m 0 = F 1`;
* (e.localleading) (04:338-342), "the first for $q\ge1$, the second for $q\ge2$ and if the first three
  derivatives … vanish" → `f m 1 = gaussLeading K.params m 2 F X` (`= ½E[D²F(1)[A,A]]`), and
  `f m 2 = gaussLeading K.params m 4 F X` (`= E[D⁴F(1)[A,A,A,A]]/24`), M1 `gaussLeading` with the
  covariance of the Gaussian field with energy `½⟨A, K_mA⟩` (read under `KmDomain`, asserted);
* "a constant $C(N,q,F)$ … for all $m\le M$, in the setting of c.exit. The constant does not depend on
  the choice of $\beta_{**}$ and~$\delta$" (04:332-337) → `∀ Cx > 0, ∃ C` before `β_**`, `δ`, `j`,
  `β̄`, the bound for every exit data with `ExitAtTh θ Cx βss` (every floor `β_**`;
  finding 2: no floor `β₁`, as in `SharedCovExp`), every `β ≥ β̄`, the exit
  level, every allowed side and history, every `m ≤ M` (the form of `SharedCovExp`);
  `E_m[F]` is M1 `expM` (periodic extension), with the law a probability measure and `F` integrable;
* the remark 04:345 → the named part `Remark`;
* "the expansion~\eqref{e.localexp} determines its coefficients" (12:379) → the named part `Unique`.
Difference: `θ` for `51/121`. -/
def Expansion (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧ ∀ θ : ℝ, K.IsTwoLoopNumber θ →
  ∀ (q : ℕ) (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    ∃ f : ℕ → ℕ → ℝ,
      (∀ i, i ≤ q → ∃ lim : ℝ, Tendsto (fun m => f m i) atTop (nhds lim)) ∧
      (∀ m, f m 0 = F 1) ∧
      (1 ≤ q → ∀ m, f m 1 = gaussLeading K.params m 2 F X) ∧
      (2 ≤ q → (∀ i : ℕ, 1 ≤ i → i ≤ 3 → derivForm F X i = 0) →
        ∀ m, f m 2 = gaussLeading K.params m 4 F X) ∧
      ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, ∀ (βss δ : ℝ) (j : ℕ) (βbar : ℝ),
        K.ExitAtTh θ Cx βss δ j βbar → ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
        ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
          (IsProbabilityMeasure (Fl.law m hm) ∧ Integrable (torusObs (Fl.side m) F) (Fl.law m hm)) ∧
          |expM Fl m hm F - ∑ i ∈ Finset.range (q + 1), f m i * Fl.βs m ^ (-(i : ℤ))| ≤
            C * Fl.βs m ^ (-((q : ℤ) + 1))

/-- **The bound (e.localexp) for coefficients `f` of order `q`** (04:332-337): the last clause of
`Expansion` for given `θ`, `q`, `F` and `f` (the same proposition): for every constant
`C_x > 0` of c.exit a constant `C`, and at every exit data with the conclusions of c.exit, every `β ≥ β̄`,
the exit level, every allowed side and history and every `m ≤ M`, `U_m` is defined, its law is a
probability measure, `F` is integrable and `|E_m[F] - Σ_{i≤q} f_{m,i} β_m^{-i}| ≤ C β_m^{-q-1}`. -/
def Bound {N : ℕ} {ε : ℝ} (K : Construction N ε) (θ : ℝ) (q : ℕ) (F : Field ℤ (SU N) → ℝ)
    (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, ∀ (βss δ : ℝ) (j : ℕ) (βbar : ℝ),
    K.ExitAtTh θ Cx βss δ j βbar → ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
      (IsProbabilityMeasure (Fl.law m hm) ∧ Integrable (torusObs (Fl.side m) F) (Fl.law m hm)) ∧
      |expM Fl m hm F - ∑ i ∈ Finset.range (q + 1), f m i * Fl.βs m ^ (-(i : ℤ))| ≤
        C * Fl.βs m ^ (-((q : ℤ) + 1))

/-- **The coefficients are determined by the expansion** (12:379, "For fixed~$m$ we have
$\beta_m\to\infty$ as $\beta\to\infty$, so the expansion~\eqref{e.localexp} determines its coefficients.
Hence the numbers $f_{m,j}$ do not depend on~$q$"; as in `CovExpForm`): for
any two coefficient families `f`, `f'` of orders `q`, `q'` with the bound (e.localexp) (`Bound`, the
bound of `Expansion`), `f_{m,i} = f'_{m,i}` for every `m` and `i ≤ min q q'`. -/
def Unique (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ (q q' : ℕ) (F : Field ℤ (SU N) → ℝ) (f f' : ℕ → ℕ → ℝ),
    Bound K θ q F f → Bound K θ q' F f' → ∀ m i, i ≤ min q q' → f m i = f' m i

/-- **p.local**: the expansion, the remark (04:345) and the uniqueness of the coefficients (12:379). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := Expansion N ε K ∧ Remark N ∧ Unique N ε K

end LocalExp

/-! ## Section 5: covariances, σ, the least energy and the coupling -/

namespace CovExp

/-- **x.covexp** (05:10-31): (e.covexp), (e.covleading), converging coefficients, the constant independent
of `β_**` and `δ` (05:27). The fixed form (`M2.CovExpForm`, target.lean:368): `KmDomain`,
and for every `q` and smooth gauge invariant `F`, `F'` of the finite sets `X`, `X'` coefficients `v̄`
with `SharedCovExp` (`v̄_{m,0} = quadCov`, the covariance of the quadratic parts, (e.covleading) 05:17-20;
limits; for every `C_x > 0` an error constant before `β_**`, `δ`, no floor). Clause map in the doc of
`SharedCovExp`. Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → CovExpForm K θ

end CovExp

namespace Sigma

/-- **x.sigma** (05:115-134): (e.normalising) well defined and convergent, (e.sigma), `σ_m` bounded above
and below independently of `m`. The fixed form (`M2.SigmaForm`, target.lean:381): for a
flow with `q ≥ 2` and the shared coefficients of the plaquette to order two, `0 < v₀ ≤ v̄_{m,0} ≤ V₀`
(05:120, 05:134), `σ_m = v̄_{m,0}^{1/2}` ((e.normalising) with (e.covleading), and (e.sigma) through the
`sigma`), `CouplingNumbersConverge` of the pair of formulas (05:120), and the exponential approach
of `a_{m,1}`, `a_{m,2}` to `-κ log b`, `-θκ² log b` (p.coefficients and p.perturbative(iv), 05:105-106).
Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → SigmaForm K θ

end Sigma

namespace FVariance

/-- **x.fvariance** (05:136-143). Clause map, for `F = ρ(U(p))`, in the setting of Section 5 (05:6-8: the
exit data of c.exit, `m ≤ M`):
* "The variance of~$F$ is positive" (05:136) → `0 < var_m`, `var_m = covM … plaqRhoZ plaqRhoZ` (the
  variance of the periodic extension, as in `CovBoundTh`), with `μ_m` a law of s.hs and a probability;
* "$\cgm_{*,m}=1/\var_m[F]$" (05:136, by l.hs) → `cgmStar = ofReal (var_m)⁻¹`;
* "the minimum is attained exactly at the solution $\cH_m^{-1}\partial F$, divided by $\var_m[F]$"
  → the solution exists (`IsHSInverse` of the gradient of `ρ`), every solution divided by `var_m` attains
  the least energy (`IsLeastEnergyField`), and every field which attains it equals this one `μ_m`-a.e.;
* (e.fvariance) (05:139-143) "with a constant which depends only on~$N$" → `|β_m² var_m - σ_m²| ≤ C/β_m`;
* (e.responsevalue) (01:127-131, proved at 05:143 for $m\le M$) → `|σ_m² cgm_{*,m} - ā_m²| ≤ C ā_m`, i.e.
  `cgm_{*,m} = (ā_m²/σ_m²)(1 + O(ā_m⁻¹))` (`σ_m` bounded below, x.sigma);
* the constants are chosen before `β_**`, `δ` (05:8), with a floor: `∀ C_x > 0, ∃ C β₁`.
asserted for `0 < m`, with `IsHSLaw μ_m` (the clauses of `ObservedUpTo` at `m`).
when the transition energy `τ_{0,m}` is regular (`TransRegular`, the domain of `cgm`; p.composed, 02:219):
asserted for `0 < m`, with `IsHSLaw μ_m` (the clauses of `ObservedUpTo` at `m`).
Differences: the floor, and `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧ ∀ θ : ℝ, K.IsTwoLoopNumber θ →
  ∀ Cx : ℝ, 0 < Cx → ∃ C β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss → ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ),
    K.ExitAtTh θ Cx βss δ j βbar → ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : Fl.Def m,
      IsHSLaw (Fl.law m hm) ∧ (∀ h : 0 < m, Fl.TransRegular 0 m hm h) ∧
      IsProbabilityMeasure (Fl.law m hm) ∧
      0 < covM Fl m hm plaqRhoZ plaqRhoZ ∧
      Fl.cgmStar m hm = ENNReal.ofReal (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹ ∧
      (∃ Xs, IsHSInverse (Fl.law m hm) (gradField (L := Fl.side m) plaqRho) Xs) ∧
      (∀ Xs, IsHSInverse (Fl.law m hm) (gradField (L := Fl.side m) plaqRho) Xs →
        IsLeastEnergyField (Fl.law m hm) plaqRho
            (fun U => (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹ • Xs U) ∧
          ∀ X, IsLeastEnergyField (Fl.law m hm) plaqRho X →
            X =ᵐ[Fl.law m hm] fun U => (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹ • Xs U) ∧
      |Fl.βs m ^ 2 * covM Fl m hm plaqRhoZ plaqRhoZ - K.sigma m ^ 2| ≤ C / Fl.βs m ∧
      |K.sigma m ^ 2 * (Fl.cgmStar m hm).toReal - Fl.abar m hm ^ 2| ≤ C * Fl.abar m hm

end FVariance

namespace GY

/-- **x.gy** (05:145-158), for the pair of formulas `c_m`, `c'_m` of (e.normalising)
(`normalisingC N b Fd.a v̄`, `normalisingC'Th N b θ Fd.a v̄`; the pair of x.sigma). Clause map:
* "$\bar v_{m,0},\bar v_{m,1},\bar v_{m,2}$ the coefficients in~(e.covexp) for $F=F'=\rho(U(p))$"
  (05:115) → `SharedCovExp K θ plaqRhoZ plaqRhoZ plaqSupport plaqSupport 2 vbar` (the support of the
  plaquette fixed, M2-LATE 1); `s_m`, `s'_m` from the numbers of `Fd`;
* (e.gy) "for $m\le M$, $|1/g_m-y_m|\le C\beta_m^{-2}$" (05:145-148) → `|gInv - ySeqTh| ≤ Cβ_m^{-2}` at
  every exit data above the floor, every `β ≥ β̄`, the exit level, every allowed side and history and
  every `m ≤ M`, with the domain of (e.gm) (`IsHSLaw`, `0 < σ_m`, `0 < cgm_{*,m} < ⊤`) asserted;
* "If $\beta_{**}$ is large, … $\beta_m/2\le g_m^{-1}\le2\beta_m$ for $m\le M$" (05:158) → the same
  floor `β₁` (`β₁(N)`);
* the constant depends only on `N` (and the flow): `C`, `β₁` before `β_**`, `δ`.
Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ (q : ℕ) (Fd : PertFlow K q), 2 ≤ q →
  ∀ vbar : ℕ → ℕ → ℝ, SharedCovExp K θ plaqRhoZ plaqRhoZ plaqSupport plaqSupport 2 vbar →
  ∀ Cx : ℝ, 0 < Cx → ∃ C β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss → ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ),
    K.ExitAtTh θ Cx βss δ j βbar → ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
    ∀ F : Flow K, F.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∃ hm : F.Def m,
      (IsHSLaw (F.law m hm) ∧ 0 < K.sigma m ∧ 0 < F.cgmStar m hm ∧ F.cgmStar m hm < ⊤) ∧
      |F.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) m hm -
          F.ySeqTh θ Fd.a m| ≤ C * F.βs m ^ (-2 : ℤ) ∧
      F.βs m / 2 ≤ F.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) m hm ∧
      F.gInv (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar) m hm ≤ 2 * F.βs m

end GY

namespace Normalising

/-- **x.normalising** (01:138-142, "The numbers $c_m$ and~$c'_m$ are the only ones for which …";
05:186-190). The fixed form (`M2.NormalisingForm`, target.lean:397): above a floor, at
every exit data with the conclusions of c.exit, every pair with `IsNormalisingTh` equals the pair of the
formulas (e.normalising) for the numbers of any flow with `q ≥ 2` and the shared plaquette coefficients;
hence it does not depend on the exit data. Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → NormalisingForm K θ

end Normalising

/-! ## Section 1: Theorems A, B, C, F and Corollary 1.1 -/

namespace TheoremB

/-- **Theorem t.maxwellflow** (01:108-114), the form of `hB` of `root_of_nodes`. Clause map (
`MaxwellFlowAt`, Paper/Defs/Main.lean:124, with `θ`): "positive constants $\delta$, $\bar\beta$, $L_1$" →
the exit data, for which the part holds above a floor (`ModularPartTh`; 01:44 "chosen in
this order in Corollary c.exit, after one lower bound on~$\beta_M$"); "$c$ and~$C$" → `∃ c C` inside;
"the observations up to this scale are defined" → `ObservedUpTo`; "$\bar a_0=\beta$", "$\bar a_M\in[3,C]$",
"decreases", the recursion with `θ` for `51/121` → the clauses of `MaxwellFlowAtTh`.
Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ModularPartTh K θ (K.MaxwellFlowAtTh θ)

end TheoremB

namespace TheoremC

/-- **Theorem t.flow for the pair of formulas** (01:144-151 with 01:142, "their formulas are in
(e.normalising)"; 05:160-162): for every flow `Fd` with `q ≥ 2` and the shared coefficients `v̄` of the
plaquette to order two, the pair `(c_m, c'_m)` of (e.normalising) gives Theorem C at every exit data above
a floor (`FlowAtTh`: `IsNormalisingTh` of the pair, `ObservedUpTo`, `CouplingDomain`,
`|g_0^{-1} - β| ≤ Cβ^{-2}` and (e.flow)). Used by x.normalising (05:186, "By Theorem t.flow,
$g_i^{-1}=\beta+O_m(1)$", for this coupling). -/
def PairPart (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ (q : ℕ) (Fd : PertFlow K q), 2 ≤ q →
  ∀ vbar : ℕ → ℕ → ℝ, SharedCovExp K θ plaqRhoZ plaqRhoZ plaqSupport plaqSupport 2 vbar →
    ModularPartTh K θ fun δ j βbar =>
      K.FlowAtTh θ δ j βbar (normalisingC N K.b Fd.a vbar) (normalisingC'Th N K.b θ Fd.a vbar)

/-- **Theorem t.flow, the root form** (`hC` of `root_of_nodes`): above a floor, at every exit
data, some pair with converging numbers gives Theorem C. Its witness is the pair of `PairPart` with
x.sigma, p.perturbative and x.covexp. -/
def RootPart (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ModularPartTh K θ fun δ j βbar =>
    ∃ cs cs' : ℕ → ℝ, K.CouplingNumbersConverge cs cs' ∧ K.FlowAtTh θ δ j βbar cs cs'

/-- **Theorem t.flow** (01:144-151). Clause map (`FlowAt`, Paper/Defs/Main.lean:142, with `θ`):
"positive constants $\delta$, $\bar\beta$, $L_1$" → the exit data above a floor (`ModularPartTh`); "$C$" →
`∃ C` inside `FlowAtTh`; "$|g_0^{-1}-\beta|\le C\beta^{-2}$" and (e.flow) (01:147-150) → its clauses, with
`g_m` of (e.gm) for the numbers `c_m`, `c'_m`; "The numbers $\sigma_m$, $c_m$ and $c'_m$ … converge, and
their formulas are in (e.normalising)" (01:142) → `PairPart` (the formulas) and `RootPart` (some
converging pair, the root form). Difference: `θ` for `51/121`; `PairPart` is added for x.normalising
(report §3). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PairPart N ε K ∧ RootPart N ε K

end TheoremC

namespace Clock

/-- **Corollary c.clock** (01:155-162), the form of `hK` of `root_of_nodes`: "In the setting of
Theorem~\ref{t.flow}" → every normalising pair (x.normalising reads the pair of the formulas
), every exit data above a floor; no premise of convergence (the numbers are
characterised by the normalising property, 01:138-142; their convergence is x.sigma's, read by t.flow, and the
proof of the clock, 05:164-170, does not use it); the bound for $m\le M$ and "$g_M$ lies between
two positive numbers which depend only on~$N$" → `ClockAtTh` (`∃ C gl gu` inside; `R_e` of `θ`).
Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ModularPartTh K θ fun δ j βbar => ∀ cs cs' : ℕ → ℝ,
    K.IsNormalisingTh θ δ j cs cs' → K.ClockAtTh θ δ j βbar cs cs'

end Clock

namespace TheoremF

/-- **Theorem t.expansion** (01:211-218), the form of `hF` of `root_of_nodes`: "In the setting of
Theorem~\ref{t.flow}" → every normalising pair (no premise of convergence;
01:138-142), every exit data above a floor;
"$q\ge0$ … $F,F'$ smooth gauge invariant functions of finitely many links … evaluated at the periodic
extension", "numbers $v_{m,0},\ldots,v_{m,q}$, which do not depend on $\beta$ and~$L$ and converge",
"$C$ depending on $N$, $q$, $F$ and~$F'$", the bound for $m\le M$ with $\E_m\ip{\partial F}{\cH_m^{-1}
\partial F'}$ (`meanGradPair` at every `IsHSInverse` solution, which exists), and "$v_{m,0}$ is the
covariance of the quadratic parts" (`quadCov`) → `ExpansionAtTh`. Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ModularPartTh K θ fun δ j βbar => ∀ cs cs' : ℕ → ℝ,
    K.IsNormalisingTh θ δ j cs cs' → K.ExpansionAtTh θ δ j βbar cs cs'

end TheoremF

/-! ## Theorem A and its split -/

namespace XiCov

/-- **t.xi.cov** (Steps 1-2 of the proof of Theorem t.xi, 05:228-249). Clause map:
* "We fix such a multiple $R$ of four, depending only on~$N$" (05:234) → `∃ R`, `4 ∣ R`, `4 ≤ R`, after the
  constant `C_x` of c.exit and before the floor `β₁` of `β_**` ("We choose $\beta_{**}$ so large", 05:234;
  the order of the constants);
* (e.lowercorr) "$\cov_M[F_0,F_R]\ge c\,\var_M[F_0]$ and $\cov_M[F_0,F_R]\ge c\,\beta_M^{-2}$, where
  $0<c<1$" (05:235-239) → `∃ c`, `0 < c < 1`, before the floor, with both bounds (`covM` of `plaqFn 0`,
  `plaqFn R`, M1);
* "$\beta_M\le2g_M^{-1}$ is bounded uniformly in $L$" (05:260) → an absolute floor `a > 0`,
  chosen after the exit data and before `β` and `L`, `a ≤ cov_M[F_0, F_R]` (the absolute floor,
  which M1 Witness keeps);
* "Let $\bar F_R$ be the conditional expectation of $F_R$ given $U_0$" (05:241) → M1 `CondExp.Fbar`
  (the integral against the law of `U_M` given `U_0`, M1 `Joint.Given`);
* (e.condcov) (05:244-247), "If the torus is large" (05:243) → for allowed sides `L ≥ L₃(β)`:
  `cov_0[F̄_0, F̄_R] = cov_M[F_0, F_R]` and `var_0[F̄_0] ≤ var_M[F_0]`, under Wilson's law on the torus;
* "$\bar F_0$ is a function of the links in~$Y_0$" (05:256), "values in $[0,2]$", "gauge invariant"
  (05:248), "$\bar F_R=\theta_{4y}\bar F_0$" with `y = (Rℓ_M/4)e₄` (05:248-249) → a Borel function `H`
  on `SU(N)^{Y_0}` (M1 `CondExp.Y0 h`, `h = xiHeight K R M`), invariant under the gauge
  transformations at the endpoints, with values in `[0, 2]`, `F̄_0 = H ∘ restr`, `F̄_R = H ∘ restr ∘ sh_{4y}`
  (the form of M1 `CondExp.Stmt` (a), which M1 `Witness` takes).
Differences: `θ` for `51/121`; the bounds of Step 1 are stated on the large allowed tori `L ≥ L₃` only. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx →
    ∃ R : ℕ, 4 ≤ R ∧ 4 ∣ R ∧ ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss →
    ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ), K.ExitAtTh θ Cx βss δ j βbar →
    ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
      ∃ L₃ : ℕ, ∀ F : Flow K, F.IsExitFlowTh θ j β M → L₃ ≤ (F.side 0 : ℕ) → ∃ hM : F.Def M,
        (c * covM F M hM (plaqFn 0) (plaqFn 0) ≤ covM F M hM (plaqFn 0) (plaqFn R) ∧
          c * F.βs M ^ (-2 : ℤ) ≤ covM F M hM (plaqFn 0) (plaqFn R)) ∧
        a ≤ covM F M hM (plaqFn 0) (plaqFn R) ∧
        ProbabilityTheory.covariance (CondExp.Fbar F M hM 0) (CondExp.Fbar F M hM R)
            (wilsonLaw (F.side 0) β) = covM F M hM (plaqFn 0) (plaqFn R) ∧
        ProbabilityTheory.variance (CondExp.Fbar F M hM 0) (wilsonLaw (F.side 0) β) ≤
          covM F M hM (plaqFn 0) (plaqFn 0) ∧
        ∃ H : (↥(CondExp.Y0 (xiHeight K R M)) → SU N) → ℝ, Measurable H ∧
          (∀ u, 0 ≤ H u ∧ H u ≤ 2) ∧ InfVol.GaugeInvY (CondExp.Y0 (xiHeight K R M)) H ∧
          (∀ U, CondExp.Fbar F M hM 0 U =
            H (InfVol.restr (CondExp.Y0 (xiHeight K R M)) (periodic (F.side 0) U))) ∧
          ∀ U, CondExp.Fbar F M hM R U =
            H (InfVol.restr (CondExp.Y0 (xiHeight K R M))
              (translate (Pi.single 3 (4 * (xiHeight K R M : ℤ))) (periodic (F.side 0) U)))

end XiCov

namespace XiLimit

/-- **t.xi.limit** (Step 3 of the proof of Theorem t.xi, 05:250-270), with M1 Witness (
decisions 6.1-6.2). Clause map:
* `R` as in t.xi.cov: after the constant `C_x` of c.exit, before the floor `β₁` (05:234;
  M2A7A finding 4);
* "Let $L$ tend to infinity along a sequence of multiples of $L_1\ell_M$ for which the laws converge
  weakly to~$\mu_\beta$" (05:250) → every `μ` with `IsInfiniteVolumeLimit N β (K.sideA j M) μ`;
* the function `F̄` of the links of `Y_0` (05:256), gauge invariant with values in `[0, 2]` (05:248,
  05:268), "$\cov_{\mu_\beta}[\bar F,\theta_{4y}\bar F]>0$" (e.infcorr) → a continuous gauge invariant
  `Hh` depending on `Y_0` with values in `[0, 2]` and `cov_μ[Hh, Hh ∘ sh_{4y}] ≥ a`, with `a` chosen after
  the exit data and before `β` (the floor of t.xi.cov divided by four, M1 Witness).
Difference: the paper's `F̄` is only measurable and its bound is relative to the variance (e.infcorr);
the Lean route keeps the absolute floor and a continuous witness (M1 Witness). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx →
    ∃ R : ℕ, 4 ≤ R ∧ 4 ∣ R ∧ ∃ β₁ : ℝ, ∀ βss : ℝ, β₁ ≤ βss →
    ∀ (δ : ℝ) (j : ℕ) (βbar : ℝ), K.ExitAtTh θ Cx βss δ j βbar →
    ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
      ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideA j M) μ →
        ∃ Hh : Field ℤ (SU N) → ℝ, Continuous Hh ∧ GaugeInv Hh ∧
          DependsOn Hh (CondExp.Y0 (xiHeight K R M) : Set (Link ℤ)) ∧ (∀ U, 0 ≤ Hh U ∧ Hh U ≤ 2) ∧
          a ≤ ProbabilityTheory.covariance Hh
            (fun U => Hh (translate (Pi.single 3 (4 * (xiHeight K R M : ℤ))) U))
            (μ : Measure (Field ℤ (SU N)))

end XiLimit

namespace XiTransfer

/-- **t.xi.transfer** (Steps 4-5 of the proof of Theorem t.xi, 05:271-302, with Core `correlationLength`,
the supremum form of Correlation.lean:117-127; M1 Murp and LastStep). Clause map:
* the infinite-volume limit `μ_β` along multiples of an even side (05:250, 05:276 "on a torus of even
  side"), `β ≥ 0` → `IsInfiniteVolumeLimit N β L₂ μ`, `Even L₂`;
* `G = F̄ - E[F̄]` depending on links with `|x_4| ≤ h` (05:289), `h = Rℓ_M/4` → a continuous gauge
  invariant `Hh` of a finite set of links in the slab, values in `[0, 2]` (so `|G| ≤ 2`);
* (e.infcorr) with the absolute floor `a` → `a ≤ cov_μ[Hh, Hh ∘ sh_{4h e₄}]`;
* "$\xi(\beta)\ge R\ell_M/(2\log(1/c))$" (05:300-301) → `ξ(μ) ≥ 2h/log(8/a)` (M1 LastStep's form, with
  the absolute floor; `a ≤ 4`);
* "For $N\ge2$" (01:4, the standing assumption) → `2 ≤ N`.
Difference: the floor is absolute, and the bound is `2h/log(8/a)` in place of `2h/log(1/c)`. -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N → ∀ β : ℝ, 0 ≤ β → ∀ L₂ : ℕ+, Even (L₂ : ℕ) → ∀ μ : ProbabilityMeasure (Field ℤ (SU N)),
    IsInfiniteVolumeLimit N β L₂ μ → ∀ h : ℕ, 1 ≤ h →
    ∀ Hh : Field ℤ (SU N) → ℝ, Continuous Hh → GaugeInv Hh →
      (∃ Y : Finset (Link ℤ), (∀ e ∈ Y, |e.1 3| ≤ (h : ℤ) ∧ |e.tgt 3| ≤ (h : ℤ)) ∧
        DependsOn Hh (Y : Set (Link ℤ))) →
      (∀ U, 0 ≤ Hh U ∧ Hh U ≤ 2) → ∀ a : ℝ, 0 < a →
      a ≤ ProbabilityTheory.covariance Hh (fun U => Hh (translate (Pi.single 3 (4 * (h : ℤ))) U))
          (μ : Measure (Field ℤ (SU N))) →
        a ≤ 4 ∧ ENNReal.ofReal (2 * h / Real.log (8 / a)) ≤ correlationLength μ

end XiTransfer

namespace TheoremA

/-- **Theorem t.xi** (01:25-31 with (e.Re) 01:38-41), the form of `hA` of `root_of_nodes`. Clause map
(`TheoremAAt`, Paper/Defs/Main.lean:96, with `θ`): "$c>0$ and $\bar\beta<\infty$, depending only on
$N$" → the exit data above a floor (`ModularPartTh`; 01:44, "All theorems … use the same $\delta$, $L_1$
and~$\bar\beta$") and `∃ c` inside; "every infinite-volume limit~$\mu_\beta$" → every `μ` along multiples of
the allowed unit `sideA j M` (01:23, "along the sides specified in Theorem~\ref{t.flow}"); `ξ(β)` → Core
`correlationLength` (its agreement with the spectral definition of 01:23 is x.xispectral);
"$\xi(\beta)\ge c\beta^{-51/121}\exp(12\pi^2\beta/(11N^2))$" → with `θ`. Difference: `θ` for `51/121`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ModularPartTh K θ (K.TheoremAAtTh θ)

end TheoremA

namespace XiSpectral

/-- **x.xispectral** (05:271-282 with 01:23; Core Correlation.lean:117-127 is prose): the transfer
operator of Step 4 exists and the correlation length defined by its spectrum is Core's supremum.
Clause map:
* "$\mu_\beta$" (01:23) → an infinite-volume limit along multiples of an even side, `β ≥ 0` (the
  hypotheses of M1 Murp);
* "it defines a self-adjoint operator on the Hilbert space obtained from~$\mathcal A_+$" (05:278) → a
  realisation exists (`IsTransferRealisation`, complete `E`), and for every realisation `T` is
  self-adjoint;
* "the shift is a contraction", "nonnegative by the second inequality in (e.rp)" (05:278) →
  `0 ≤ ⟨Tv, v⟩`, `‖Tv‖ ≤ ‖v‖`;
* "The constants are fixed by this operator" (05:282) → `T(ι1) = ι1`;
* "This complement is not zero" (01:23) → `(ℝ ∙ ι1)ᗮ ≠ ⊥`;
* "$e^{-1/\xi(\beta)}$ is the largest point of the spectrum of this operator on the orthogonal
  complement of the constants" (01:23, 05:282) with `ξ` = Core `correlationLength` → `T` has a restriction
  `T'` to `(ℝ ∙ ι1)ᗮ` (it maps the complement to itself, being self-adjoint and fixing `ι1`), and
  `expNegInv ξ` is the greatest element of its spectrum (the restriction is unique);
* "For $N\ge2$" (01:4, the standing assumption) → `2 ≤ N` (for `N = 0`
  every field is `1`, and the realisation `ℝ`, `ι Ψ = Ψ 1`, `T = id` has `(ℝ ∙ ι1)ᗮ = ⊥`;
  this counterexample is thereby excluded).
Not in the root closure; the fidelity statement for 01:25-31. -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N → ∀ β : ℝ, 0 ≤ β → ∀ L₂ : ℕ+, Even (L₂ : ℕ) → ∀ μ : ProbabilityMeasure (Field ℤ (SU N)),
    IsInfiniteVolumeLimit N β L₂ μ →
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (ι : (Field ℤ (SU N) → ℝ) → E) (T : E →L[ℝ] E), IsTransferRealisation μ ι T) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (ι : (Field ℤ (SU N) → ℝ) → E) (T : E →L[ℝ] E), IsTransferRealisation μ ι T →
        IsSelfAdjoint T ∧ (∀ v : E, 0 ≤ inner ℝ (T v) v ∧ ‖T v‖ ≤ ‖v‖) ∧ T (ι 1) = ι 1 ∧
        (ℝ ∙ ι 1)ᗮ ≠ ⊥ ∧
        ∃ T' : (ℝ ∙ ι 1)ᗮ →L[ℝ] (ℝ ∙ ι 1)ᗮ, (∀ w, (T' w : E) = T w) ∧
          IsGreatest (spectrum ℝ T') (expNegInv (correlationLength μ))

end XiSpectral

/-! ## Section 12: local functions -/

namespace TreePolyN

/-- **Lemma l.treepoly** (12:59-74; the objects of 12:4-6, 12:47-56). Polynomials are `ZPoly` (S12:
kernels without factorial, `ZPoly.eval`, `ZPoly.wnorm` = `‖·‖°_ν`), of degree at most `d` (`DegLE`) with
symmetric forms (`IsSymm`) and `‖P‖°_ν < ∞`; `(P∘𝒲)_k(A)` is `compW P k A` (the `k`-th Taylor
coefficient of `s ↦ P(𝒲^s(A))`, 12:56) and its polynomial `compWPoly P k`. Clause map:
* "the function $s\mapsto P(\mathcal W^s(A))$ is analytic near zero. Let $(P\circ\mathcal W)_k(A)$ be its
  $k$-th Taylor coefficient" (12:57, with 12:53) → for `A` of finite support,
  `AnalyticAt ℝ (s ↦ P(𝒲^s(A))) 0` (so that `compW P k A`, the `k`-th Taylor coefficient, is the paper's;
  this is its domain);
* (i) "$(P\circ\mathcal W)_k$ is a polynomial of degree at most $d+k$" → for `A` of finite support
  `compW P k A = (compWPoly P k).eval A`, with `compWPoly P k` of degree `≤ d + k` and symmetric;
  "$\|(P\circ\mathcal W)_k\|^\circ_{\nu/2}\le C(N,d,k,\nu)\|P\|^\circ_\nu$" → `∃ C` after `ν, d, k`;
  parity `j ↦ j + k` (`ZPolyParity`); "$(P\circ\mathcal W)_0$ vanishes on gradients" (its forms, M1
  `Form.VanishesOnGrad` of `CKern.toForm`), "and it equals~$P$ if $P$ vanishes on gradients"
  (kernels); "If $P$ is constant and $k\ge1$, then $(P\circ\mathcal W)_k=0$";
* (ii) "$r_0\ge1$, $A$ with finite support and $|A_e|\le r_0$", the cube `Y` of radius `R ≥ 1`
  (12:30), "$\mathbf 1_Y\mathcal W^s(A)$" → M1 `boxRestrict R (Wfill s A)`; "$0<s\le c(N)/(Rr_0)$" → `∃ c`
  before `ν`, `d`, `n`; the bound with `C(N,q,d,ν)` → `∃ C` after `ν, d, n`;
* (ii) the logarithm is defined on the links of the cube (12:53, "where $\log$ is the inverse of $\exp$
  near the identity. This is defined if $|s|$ times the sum of $|A_{e'}|$ over the links~$e'$ of the loop
  of~$e$ is at most a small constant $c(N)$"; 12:89, the loops of the links of `Y` have at most `8R+1`
  links) → for `0 < s ≤ c/(Rr₀)` and every link `e` of the box, the logarithm series of the loop holonomy
  `(g_VV)_e`, `V = exp(sA)`, converges absolutely (M1 `LogSeriesSummable`) and `exp(log (g_VV)_e) = (g_VV)_e`
  (so `Wfill s A` is the paper's field on `Y`).
Differences: the order `n` of (ii) is any `n ≥ 0` (the paper's `n = 2q+3`, 12:6; the constant depends
on `n`); `2 ≤ N` as in M1 TreePoly (the standing assumption). -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N →
  (∀ ν : ℝ, 0 < ν → ∀ d k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ZPoly N, P.DegLE d → P.IsSymm →
    ZPoly.wnorm ν P ≠ ⊤ →
      (∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite →
        AnalyticAt ℝ (fun s => P.eval (Wfill s A)) 0 ∧ compW P k A = (compWPoly P k).eval A) ∧
      (compWPoly P k).DegLE (d + k) ∧ (compWPoly P k).IsSymm ∧
      ZPoly.wnorm (ν / 2) (compWPoly P k) ≤ ENNReal.ofReal C * ZPoly.wnorm ν P ∧
      (∀ j : ℕ, ZPolyParity P j → ZPolyParity (compWPoly P k) (j + k)) ∧
      (∀ l : ℕ, (CKern.toForm (compWPoly P 0 l)).VanishesOnGrad) ∧
      ((∀ l : ℕ, (CKern.toForm (P l)).VanishesOnGrad) → compWPoly P 0 = P) ∧
      (P.DegLE 0 → 1 ≤ k → compWPoly P k = 0)) ∧
  ∃ c : ℝ, 0 < c ∧
  (∀ (R : ℕ) (r₀ : ℝ), 1 ≤ R → 1 ≤ r₀ →
    ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ r₀) →
    ∀ s : ℝ, 0 < s → s ≤ c / (R * r₀) → ∀ e : Link ℤ, InBox R e →
      LogSeriesSummable ((loopHol (expField (s • A)) 0 e.1 e.2 : SU N) : Matrix (Fin N) (Fin N) ℂ) ∧
      expSU (logSU (loopHol (expField (s • A)) 0 e.1 e.2)) = loopHol (expField (s • A)) 0 e.1 e.2) ∧
  ∀ ν : ℝ, 0 < ν → ∀ d n : ℕ, ∃ C : ℝ, ∀ (R : ℕ) (r₀ : ℝ), 1 ≤ R → 1 ≤ r₀ →
    ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≠ ⊤ →
    ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ r₀) →
    ∀ s : ℝ, 0 < s → s ≤ c / (R * r₀) →
      |P.eval (boxRestrict R (Wfill s A)) - ∑ k ∈ Finset.range (n + 1), s ^ k * compW P k A| ≤
        C * (ZPoly.wnorm ν P).toReal *
          (((R : ℝ) * r₀) ^ (d + n + 1) * s ^ (n + 1) + r₀ ^ (d + n) * Real.exp (-(ν * R / 2)))

end TreePolyN

namespace BackstepM

/-- **Lemma l.backstep** (12:136-142, with the setting 12:4-6, 12:96-102, 12:111-135). Clause map:
* "$n\coloneqq2q+3$" and "the actions $W_h=W_{m',h}$, $0\le h\le n$, of p.perturbative for $n$ in place
  of~$q$" (12:6, 12:111) → `Fd : PertFlow K (2q+3)` (constants after `Fd`); the chart of
  Haar measure `H` read by the vertices `Y_j` (`avgLevel`), the radius `c₁` of the logarithm
  (M1 `LogRadius`, before the thresholds) and the fixed element `X₀` of norm one
  (12:99, "a fixed element of norm $\beta_{m'}^{1/2}$");
* "$\nu,\eps>0$, $p\ge1$ and $d\ge0$, and … $\beta_m\ge C(N,q,d,\nu,p,\eps)$" → `∃ C` after them,
  `C ≤ β_m`, for every flow (any `n`, `L`, `β`, history; 12:6) and level `m`;
* "$m'\ge m$ … $U_{m'+1}$ is defined and $\beta_{m'+1}\ge\beta_m/2$" → `m ≤ m'`, `F.Def (m'+1)`;
* "$P$ a polynomial of degree at most~$d$ with $\|P\|^\circ_\nu\le1$" → `ZPoly`, `DegLE d`, `IsSymm`,
  `wnorm ν P ≤ 1`;
* `B_{m'}` (12:96-102) with `R = ⌈(log β_m)^6⌉` (`cubeRadius F m`) → M1 `Bfield (β_{m'}) c₁ X₀ R`;
* "$\|\E[P(B_{m'})|U_{m'+1}]-\mathcal S_{m'}[s,\varrho]P(B_{m'+1})\|_{L^p}\le C\beta_m^{-(n+1)/2+\eps}$",
  `s = β_{m'}^{-1/2}`, `ϱ = (β_{m'}/β_{m'+1})^{1/2}` → `eLpNorm` of order `p` under the joint law of
  `(U_{m'}, U_{m'+1})` (M1 `jointLaw`), `E[·|U_{m'+1}]` M1 `condNext`, `𝒮_{m'}[s,ϱ]` `stepMap`;
* the domain of the norm: the joint law is a probability measure, and
  "The random variables $P(B_{m'})$ and $\mathcal S_{m'}[s,\varrho]P(B_{m'+1})$ are always at most
  $C\beta_m^C$" (12:184) → both are in `L^p` of the joint law (so `condNext`, which is `0` at a
  non-integrable input, is the paper's conditional expectation); the polynomial (e.stepmap)
  (12:131-135) has degree at most `d + n` (`(P∘𝒲)_k` of degree `≤ d + k`, l.treepoly (i); `⟨f⟩_j` of
  degree `≤ deg f + j`, 12:125; 12:271) and `‖·‖°_{ν'} < ∞` for some `ν' > 0` ((e.formalbound),
  12:118-121) → `(stepMap …).DegLE (d + (2q+3))` and `ZPoly.HasFiniteNorm`.
Difference: none beyond `ZPoly` for the paper's polynomials. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : PertFlow K (2 * q + 3)) (H : HaarChart N) (c₁ : ℝ), LogRadius N c₁ →
  ∀ ν ε₁ p : ℝ, 0 < ν → 0 < ε₁ → 1 ≤ p → ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (F : Flow K) (m m' : ℕ), C ≤ F.βs m → m ≤ m' →
  ∀ hm1 : F.Def (m' + 1), F.βs m / 2 ≤ F.βs (m' + 1) →
  ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
    IsProbabilityMeasure (F.jointLaw m' hm1) ∧
    MemLp (fun pr => P.eval (Bfield (F.βs m') c₁ X₀ (cubeRadius F m) pr.1)) (ENNReal.ofReal p)
      (F.jointLaw m' hm1) ∧
    MemLp (fun pr => (stepMap K H (2 * q + 3) Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ)))
            (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).eval
          (Bfield (F.βs (m' + 1)) c₁ X₀ (cubeRadius F m) pr.2)) (ENNReal.ofReal p)
      (F.jointLaw m' hm1) ∧
    (stepMap K H (2 * q + 3) Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ)))
        (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).DegLE (d + (2 * q + 3)) ∧
    (stepMap K H (2 * q + 3) Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ)))
        (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).HasFiniteNorm ∧
    eLpNorm (fun pr => F.condNext m' hm1
          (fun U => P.eval (Bfield (F.βs m') c₁ X₀ (cubeRadius F m) U)) pr -
        (stepMap K H (2 * q + 3) Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ)))
            (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).eval
          (Bfield (F.βs (m' + 1)) c₁ X₀ (cubeRadius F m) pr.2))
      (ENNReal.ofReal p) (F.jointLaw m' hm1) ≤
    ENNReal.ofReal (C * F.βs m ^ (-(((2 * q + 3 : ℕ) : ℝ) + 1) / 2 + ε₁))

end BackstepM

end M2

end YMFlow
