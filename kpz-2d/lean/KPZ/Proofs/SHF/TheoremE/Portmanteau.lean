module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Theorem E of the SHF paper: the portmanteau theorem for the means of random measures

Source: `paper-shf/sections/07-polymer.tex:52` ("The integrals of Step 1 are bounded, so their
means converge"), `07:68` and `07:124` (the weak convergence of the means `𝐏̄^v_T → 𝐏̄_T`, used
for an open and for a closed set of paths).

Let `W k → W'` in law in a space `E`, and let `φ : E → 𝒫(X)` be continuous (for Theorem E,
`E = 𝒫(C([1,T-1],ℝ²)) × ℝ` and `φ` the first projection). Then
* `tendsto_lintegral_mean`: for bounded continuous `f ≥ 0`, `E[∫ f dφ(W k)] → E[∫ f dφ(W')]`;
* `limsup_lintegral_closed_le`: for a closed set `F`, `limsup_k E[φ(W k)(F)] ≤ E[φ(W')(F)]`
  (no measurability in `ω` of `φ(W ·)(F)` is needed: the outer approximation of `F` by bounded
  continuous functions is used inside the means).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

variable {E X : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {Ωs : ℕ → Type*} [∀ k, MeasurableSpace (Ωs k)] {Ps : ∀ k, Measure (Ωs k)}
  [∀ k, IsProbabilityMeasure (Ps k)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ∀ k, Ωs k → E} {W' : Ω → E}

/-- The test `e ↦ ∫ f dφ(e)` as a bounded continuous function on `E`. -/
noncomputable def meanTest (φ : E → ProbabilityMeasure X) (hφ : Continuous φ) (f : X →ᵇ ℝ≥0) :
    E →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun e => (φ e).toFiniteMeasure.testAgainstNN f,
      (ProbabilityMeasure.continuous_testAgainstNN_eval f).comp hφ⟩ (2 * dist f 0) fun e e' => by
    have hle : ∀ μ : ProbabilityMeasure X, (μ.toFiniteMeasure.testAgainstNN f : ℝ) ≤ dist f 0 := by
      intro μ
      have h := μ.toFiniteMeasure.testAgainstNN_lipschitz_estimate f 0
      rw [FiniteMeasure.testAgainstNN_zero, zero_add, μ.mass_toFiniteMeasure, mul_one] at h
      exact_mod_cast h
    simp only [ContinuousMap.coe_mk, NNReal.dist_eq]
    have h1 := hle (φ e)
    have h2 := hle (φ e')
    have h3 : 0 ≤ ((φ e).toFiniteMeasure.testAgainstNN f : ℝ) := NNReal.coe_nonneg _
    have h4 : 0 ≤ ((φ e').toFiniteMeasure.testAgainstNN f : ℝ) := NNReal.coe_nonneg _
    rw [abs_le]
    constructor <;> linarith

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
theorem meanTest_apply (φ : E → ProbabilityMeasure X) (hφ : Continuous φ) (f : X →ᵇ ℝ≥0)
    (e : E) : (meanTest φ hφ f e : ℝ≥0∞) = ∫⁻ x, f x ∂(φ e : Measure X) := by
  simp [meanTest, FiniteMeasure.testAgainstNN_coe_eq]

/-- **The means of the integrals of a bounded continuous test converge.** -/
public theorem tendsto_lintegral_mean (hW : TendstoInDistribution W atTop W' Ps P)
    (φ : E → ProbabilityMeasure X) (hφ : Continuous φ) (f : X →ᵇ ℝ≥0) :
    Tendsto (fun k => ∫⁻ ω, ∫⁻ x, f x ∂(φ (W k ω) : Measure X) ∂Ps k) atTop
      (𝓝 (∫⁻ ω, ∫⁻ x, f x ∂(φ (W' ω) : Measure X) ∂P)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hW.tendsto)
    (meanTest φ hφ f)
  have hm : Measurable fun e => (meanTest φ hφ f e : ℝ≥0∞) :=
    (meanTest φ hφ f).continuous.measurable.coe_nnreal_ennreal
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [lintegral_map' hm.aemeasurable hW.aemeasurable_limit] at h
  simp_rw [lintegral_map' hm.aemeasurable (hW.forall_aemeasurable _), meanTest_apply] at h
  exact h

/-- **Portmanteau for the means, closed sets.** -/
public theorem limsup_lintegral_closed_le [TopologicalSpace.PseudoMetrizableSpace X]
    (hW : TendstoInDistribution W atTop W' Ps P)
    (φ : E → ProbabilityMeasure X) (hφ : Continuous φ) {F : Set X} (hF : IsClosed F) :
    limsup (fun k => ∫⁻ ω, (φ (W k ω) : Measure X) F ∂Ps k) atTop ≤
      ∫⁻ ω, (φ (W' ω) : Measure X) F ∂P := by
  -- the limit of the means of the approximations
  have hlim : Tendsto (fun n => ∫⁻ ω, ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂(φ (W' ω) : Measure X) ∂P)
      atTop (𝓝 (∫⁻ ω, (φ (W' ω) : Measure X) F ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun n => ?_)
      (fun n => ?_) (by simp) ?_
    · have hm : Measurable fun e => (meanTest φ hφ (hF.apprSeq n) e : ℝ≥0∞) :=
        (meanTest φ hφ _).continuous.measurable.coe_nnreal_ennreal
      simp_rw [← meanTest_apply φ hφ]
      exact hm.comp_aemeasurable hW.aemeasurable_limit
    · refine Eventually.of_forall fun ω => ?_
      calc ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂(φ (W' ω) : Measure X)
          ≤ ∫⁻ _, 1 ∂(φ (W' ω) : Measure X) :=
            lintegral_mono fun x => by
              exact ENNReal.coe_le_one_iff.2 (HasOuterApproxClosed.apprSeq_apply_le_one hF n x)
        _ = 1 := by simp
    · exact Eventually.of_forall fun ω =>
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (φ (W' ω) : Measure X)
  refine ge_of_tendsto' hlim fun n => ?_
  have hk := tendsto_lintegral_mean hW φ hφ (hF.apprSeq n)
  calc limsup (fun k => ∫⁻ ω, (φ (W k ω) : Measure X) F ∂Ps k) atTop
      ≤ limsup (fun k => ∫⁻ ω, ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂(φ (W k ω) : Measure X) ∂Ps k)
          atTop :=
        limsup_le_limsup (Eventually.of_forall fun k => lintegral_mono fun ω =>
          HasOuterApproxClosed.measure_le_lintegral hF _ n)
    _ = _ := hk.limsup_eq

end KPZ.SHF.TheoremEProof
