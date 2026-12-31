module

public import KPZ.Statements.SHF.Transfer
public import KPZ.Defs.SHF.Polymer

/-!
# Statements: the continuum polymer (SHF paper, Section 7.1-7.2 and Theorem E)

Source: `paper-shf/sections/07-polymer.tex:35-37` (Lemma 7.1 `l.gaps`), `07-polymer.tex:76-81`
(Proposition 7.2 `p.exit`), `01-introduction.tex:274-290` ((e.polymer), Theorem E `t.pol`).

Conventions. For a flow `Z` of parameter `θ`, `b > 0`, `T > 2b`, the polymer `𝐏^{θ,b}_T` is a
random probability measure `Pol` with `IsPolymerOf P Z b T h Pol` (`KPZ.Defs.SHF.Polymer`); its
mean is `𝐏̄(E) = ∫ Pol(E) dP`. `𝐏_T` is the polymer of a reference limit point at `b = 1`, and
`𝐏^v_T = mollifiedPolymer η v ξ T`. `𝔯_*(T) = flowRadius P Z₀ 1 T`, `𝔯_θ(T) = flowRadius P Z
(R_*²) T`.

Departures from print:
* Clark–Mian's path measure (CM3) is not used: the polymer is defined from the limit point by its
  finite-dimensional integrals, and its existence and almost sure uniqueness is
  `PolymerExists.Stmt` (from (CM1) for limit points: Corollary 3.5 and Fatou).
* Theorem E(a): along every sequence `v_k → 0` along which the kernels converge to `Z₀`; the
  convergence in law is for the Borel σ-algebra of the weak topology on
  `ProbabilityMeasure (C([1, T-1], ℝ²)) × ℝ`.
* Lemma 7.1: along such sequences; any number `m + 2 ≥ 2` of times (the paper: `m + 1 ≥ 3`).
* "`sup_{1 ≤ t ≤ T-1} |X_t| > r`" is `∃ t, r < |X_t|` on `C([1, T-1], ℝ²)`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

/-- **The polymer of a limit point exists and is unique** (replacing (CM3)).
For every θ-limit point `Z`, `b > 0` and `T > 2b` there is a polymer `Pol` with
`IsPolymerOf P Z b T h Pol`, and two such polymers are almost surely equal. -/
def PolymerExists.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Flow Ω), IsLimitPoint η θ P Z →
  ∀ (b T : ℝ) (h : b ≤ T - b), 0 < b → 2 * b < T →
    (∃ Pol : Ω → ProbabilityMeasure (PathOn b (T - b)), IsPolymerOf P Z b T h Pol) ∧
    ∀ Pol Pol' : Ω → ProbabilityMeasure (PathOn b (T - b)),
      IsPolymerOf P Z b T h Pol → IsPolymerOf P Z b T h Pol' → Pol =ᵐ[P] Pol'

/-- **Lemma 7.1 (Fixed gaps).** Along strengths `v_k → 0` along which the kernels in units of
`R_*` converge to `Z₀`: for times `1 = t_0 < … < t_{m+1} = T - 1` with smallest gap `Δ₀`,
`0 < ς < Δ₀` and bounded continuous `ψ_1, …, ψ_n`, the vector `(N^ς(ψ_i))_i` converges in law to
`(N^{*,ς}(ψ_i))_i`. -/
def FixedGaps.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
  ∀ (T : ℝ) (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = 1 → t (Fin.last (m + 1)) = T - 1 →
  ∀ ς : ℝ, 0 < ς → (∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) →
  ∀ (n : ℕ) (ψ : Fin n → (Fin (m + 2) → Plane) →ᵇ ℝ),
    TendstoInDistribution
      (fun k ω i => gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1 ς t (ψ i) ω)
      atTop (fun ω i => gapIntegral Z₀ 1 ς t (ψ i) ω) N.P P

/-- **Proposition 7.2 (Exit).** There are `c > 0` and `T₀`, depending only on `ρ`, such that for
the plane equation in units of `R_*`, `0 < v ≤ 1` and `T ≥ T₀`, the path `Y` of the kernel
`K^1_{0,T}(0,0)` satisfies `P_*[sup_{1≤t≤T-1} |Y_t| ≥ c 𝔯_v(T)] ≥ c`. -/
def Exit.Stmt : Prop :=
  ∀ η : Mollifier, ∃ c T₀ : ℝ, 0 < c ∧
  ∀ v : ℝ, 0 < v → v ≤ 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ T : ℝ, T₀ ≤ T →
    ENNReal.ofReal c ≤
      sampledLaw η (refCutoff v) v P ξ (Set.Icc 1 (T - 1)) 0 T
        (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane))))
        {p | ∃ s ∈ Set.Icc 1 (T - 1),
          c * Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T) ≤ ‖p.2 s‖}

/-- **Theorem E(a) (Limit of the polymers of the mollified equation).** Let `T > 2`. Along
strengths `v_k → 0` along which the kernels converge to `Z₀`, the pair
`(𝐏^{v_k}_T, K^1_{0,T}(0,0))` converges in law to `(𝐏_T, K^{Z₀,1}_{0,T}(0,0))`, for the weak
topology on the probability measures on `C([1, T-1], ℝ²)`. -/
def TheoremE.partLimit.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
  ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1), 2 < T →
  ∀ Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1)), IsPolymerOf P Z₀ 1 T h Pol →
    letI : MeasurableSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := borel _
    haveI : BorelSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := ⟨rfl⟩
    TendstoInDistribution
      (fun k ω => (mollifiedPolymer η (v k) (N.ξ k) T ω,
        heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal))
      atTop (fun ω => (Pol ω, (flowKernel Z₀ 1 0 T 0 0 ω).toReal)) N.P P

/-- **Theorem E(b)-(d) (Localisation, exit, every parameter).** There are `C, c > 0` and `T₀`,
depending only on `ρ`, such that for every θ-limit point `Z` (`R_* = R_*(θ)`, `b = R_*²`) and
`T > 2R_*²`, the polymer `𝐏^{θ,R_*²}_T` satisfies
(b) `𝐏̄[sup |X_t| > z 𝔯_θ(T)] ≤ C e^{-cz²}` for `z ≥ 0`, and, if `T ≥ T₀ R_*²`,
(c) `𝐏̄[sup |X_t| ≥ c 𝔯_θ(T)] ≥ c`, and with probability at least `c/2` the polymer gives a mass
of at least `c/2` to the paths that leave the disk of radius `c 𝔯_θ(T)`.
For `θ = θ_*` this is Theorem E(b), (c) (`R_* = 1`); for general `θ`, Theorem E(d). -/
def TheoremE.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
  ∀ (T : ℝ) (h : unitLength η θ ^ 2 ≤ T - unitLength η θ ^ 2), 2 * unitLength η θ ^ 2 < T →
  ∀ Pol : Ω → ProbabilityMeasure (PathOn (unitLength η θ ^ 2) (T - unitLength η θ ^ 2)),
    IsPolymerOf P Z (unitLength η θ ^ 2) T h Pol →
    let r := flowRadius P Z (unitLength η θ ^ 2) T
    (∀ z : ℝ, 0 ≤ z →
      ∫⁻ ω, (Pol ω).toMeasure (strictExitEvent (z * r)) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
    (T₀ * unitLength η θ ^ 2 ≤ T →
      ENNReal.ofReal c ≤ ∫⁻ ω, (Pol ω).toMeasure (exitEvent (c * r)) ∂P ∧
      ENNReal.ofReal (c / 2) ≤
        P {ω | ENNReal.ofReal (c / 2) ≤ (Pol ω).toMeasure (exitEvent (c * r))})

end KPZ.SHF
