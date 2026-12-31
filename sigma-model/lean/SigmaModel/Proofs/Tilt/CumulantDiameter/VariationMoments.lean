module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal

/-! Total variation with second moments for `TiltCumulantDiameter`, P2:L5251. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltCumulantDiameter

private theorem integral_truncation_error {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {f : Ω → E} (hf : Measurable f) (hi : Integrable f μ)
    (h2 : Integrable (fun x => ‖f x‖ ^ 2) μ) {B D : ℝ}
    (hB : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ B) (hD : 0 < D) :
    ‖(∫ x, f x ∂μ) - ∫ x, ({x | ‖f x‖ ≤ D} : Set Ω).indicator f x ∂μ‖ ≤ B / D := by
  let s : Set Ω := {x | ‖f x‖ ≤ D}
  have hs : MeasurableSet s := measurableSet_le hf.norm measurable_const
  rw [← integral_sub hi (hi.indicator hs)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ‖f x‖ ^ 2 / D ∂μ := by
      apply integral_mono ((hi.sub (hi.indicator hs)).norm) (h2.div_const _)
      intro x
      change ‖f x - s.indicator f x‖ ≤ ‖f x‖ ^ 2 / D
      by_cases h : x ∈ s
      · rw [Set.indicator_of_mem h, sub_self, norm_zero]
        positivity
      · rw [Set.indicator_of_notMem h, sub_zero, le_div_iff₀ hD, pow_two]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (norm_nonneg _)
    _ ≤ _ := by rw [integral_div]; gcongr

/-- Truncating a test at norm `D` controls its change in expectation by
`2 D δ` plus the two second-moment errors, where `δ` bounds total variation. -/
theorem norm_integral_sub_le_of_tv_of_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : ProbabilityMeasure Ω) (f : Ω → E) (hsm : StronglyMeasurable f)
    (hi : Integrable f μ) (hj : Integrable f ν)
    (h2i : Integrable (fun x => ‖f x‖ ^ 2) μ) (h2j : Integrable (fun x => ‖f x‖ ^ 2) ν)
    {B₁ B₂ δ D : ℝ} (hδ : 0 ≤ δ) (hD : 0 < D)
    (hTV : Bg.tv (μ : Measure Ω) (ν : Measure Ω) ≤ ENNReal.ofReal δ)
    (hB₁ : (∫ x, ‖f x‖ ^ 2 ∂(μ : Measure Ω)) ≤ B₁)
    (hB₂ : (∫ x, ‖f x‖ ^ 2 ∂(ν : Measure Ω)) ≤ B₂) :
    ‖(∫ x, f x ∂(μ : Measure Ω)) - ∫ x, f x ∂(ν : Measure Ω)‖ ≤
      2 * D * δ + (B₁ + B₂) / D := by
  let s : Set Ω := {x | ‖f x‖ ≤ D}
  have hs : MeasurableSet s := measurableSet_le hsm.measurable.norm measurable_const
  have htr : ∀ x, ‖s.indicator f x‖ ≤ D := by
    intro x
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      exact h
    · simp [Set.indicator_of_notMem h, hD.le]
  have hb := (Bg.TotalVariationReal.proof Ω μ ν δ hδ).2 hTV E (s.indicator f) D
    (hsm.indicator hs) htr
  have h₁ := integral_truncation_error hsm.measurable hi h2i hB₁ hD
  have h₂ := integral_truncation_error hsm.measurable hj h2j hB₂ hD
  let a := ∫ x, f x ∂(μ : Measure Ω)
  let b := ∫ x, s.indicator f x ∂(μ : Measure Ω)
  let c := ∫ x, s.indicator f x ∂(ν : Measure Ω)
  let d := ∫ x, f x ∂(ν : Measure Ω)
  change ‖a - d‖ ≤ _
  calc
    _ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
      simpa only [dist_eq_norm] using (dist_triangle a c d).trans
        (add_le_add_left (dist_triangle a b c) (dist c d))
    _ ≤ _ := by
      rw [norm_sub_rev c d, add_div]
      change ‖a - b‖ + ‖b - c‖ + ‖d - c‖ ≤ _
      linarith only [show ‖a - b‖ ≤ _ from h₁, show ‖d - c‖ ≤ _ from h₂,
        show ‖b - c‖ ≤ _ from hb]

end SigmaModel.TiltCumulantDiameter
