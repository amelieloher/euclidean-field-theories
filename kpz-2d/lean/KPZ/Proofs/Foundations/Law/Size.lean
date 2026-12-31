module

public import KPZ.Statements.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Law.Observable
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Probability.Moments.Variance

/-!
# `A(T)` is well defined

Proof of `KPZ.Foundations.GrowthSizeWellDefined.Stmt` (Section 2.3, Section 8.2,
Section 8.3). By `GrowthObservable` the observable of `A` is almost surely `log p_T(0) + 𝔉_T`, so
its variance is that of `𝔉_T` (a variance does not see constants or null sets). The law of `𝔉_T`
does not depend on the white noise (`TwoEndedLaw` with `n = 1`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- The variance of the observable of `A` is the variance of the two-ended height. -/
private theorem variance_observable {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    variance (fun ω => smoothedHeight 1 (fun y => pointHeight η d v ξ (T - 1) y ω) 0) P =
      variance (twoEndedHeight η d v ξ 0 T 0 0) P := by
  have hae := (growthObservable η d v hd hv Ω P ξ hξ T hT).2
  have hm : Measurable (twoEndedHeight η d v ξ 0 T 0 0) :=
    (twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith)).2.1 0 0
  rw [variance_congr hae]
  exact variance_const_add hm.aestronglyMeasurable _

/-- The variance of the two-ended height at one point depends only on its law. -/
private theorem variance_eq_of_law {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {T : ℝ} (hT : 2 ≤ T) :
    variance (twoEndedHeight η d v ξ 0 T 0 0) P = variance (twoEndedHeight η d v ξ' 0 T 0 0) P' := by
  have hlaw := twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω' P' ξ' hξ' 1 (fun _ => 0) (fun _ => T)
    (fun _ => 0) (fun _ => 0) (fun _ => by linarith)
  have hm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) : Measurable (twoEndedHeight η d v ξ 0 T 0 0) :=
    (twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith)).2.1 0 0
  have hvar {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      variance (twoEndedHeight η d v ξ 0 T 0 0) P =
        variance (fun f : Fin 1 → ℝ => f 0)
          (P.map fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 T 0 0 ω) := by
    rw [variance_map (measurable_pi_apply 0).aemeasurable
      (Measurable.of_eval fun _ => hm hξ).aemeasurable]
    rfl
  rw [hvar hξ, hvar hξ', hlaw]

public theorem growthSizeWellDefined : GrowthSizeWellDefined.Stmt := by
  intro η v uStar hv hu
  have hd : 0 < exitCutoff η v uStar := Real.exp_pos _
  have h2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
      growthSize η v uStar P ξ T = 1 + Real.sqrt
        (variance (twoEndedHeight η (exitCutoff η v uStar) v ξ 0 T 0 0) P) := by
    have hT' : ¬ T < 2 := not_lt.2 hT
    simp only [growthSize, hT', ↓reduceIte, variance_observable hd hv.le hξ hT]
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' T
    by_cases hT : T < 2
    · simp only [growthSize, hT, ↓reduceIte]
    · rw [h2 hξ (not_lt.1 hT), h2 hξ' (not_lt.1 hT), variance_eq_of_law hd hv.le hξ hξ' (not_lt.1 hT)]
  · intro Ω _ P _ ξ hξ T hT
    rw [h2 hξ hT]
    rfl

end KPZ.Foundations
