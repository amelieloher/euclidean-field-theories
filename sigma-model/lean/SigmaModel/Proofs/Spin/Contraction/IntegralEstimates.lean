module

public import SigmaModel.Proofs.Spin.Contraction.Density
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrating derivative bounds for SpinCentredContraction

L3456–L3470. Separate the exceptional event by a measurable indicator,
then estimate the covariance through the score bound.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

/-- A moment bound on the good set and a global bound on its complement. -/
theorem integral_good_bad_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsProbabilityMeasure μ]
    {bad : Set X} (hbad : MeasurableSet bad) (v : X → E) (hv : Integrable v μ)
    (a b : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) {C : ℝ}
    (_hC : 0 ≤ C) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x)
    (hgood : ∀ x ∉ bad, ‖v x‖ ≤ a x + b x)
    (herr : ∀ x ∈ bad, ‖v x‖ ≤ C) :
    ‖∫ x, v x ∂μ‖ ≤ (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + C * (μ bad).toReal := by
  let f := bad.indicator (fun _ : X => C)
  have hf : Integrable f μ := (integrable_const C).indicator hbad
  have hm : ∀ x, ‖v x‖ ≤ a x + b x + f x := by
    intro x
    dsimp only [f]
    by_cases hx : x ∈ bad
    · rw [Set.indicator_of_mem hx]
      linarith only [herr x hx, ha₀ x, hb₀ x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact hgood x hx
  calc
    _ ≤ ∫ x, ‖v x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, a x + b x + f x ∂μ := integral_mono hv.norm ((ha.add hb).add hf) hm
    _ = _ := by
      change (∫ x, (a + b) x + f x ∂μ) = _
      rw [integral_add (ha.add hb) hf]
      change (∫ x, a x + b x ∂μ) + _ = _
      rw [integral_add ha hb]
      dsimp only [f]
      rw [integral_indicator hbad]
      simp [measureReal_def, mul_comm]

/-- Absorb the covariance and bad-event error into the pointwise derivative bound. -/
theorem derivative_good_bad_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsProbabilityMeasure μ]
    {bad : Set X} (hbad : MeasurableSet bad) (v f : X → E) (score : X → ℝ)
    (hv : Integrable v μ) (hf : Integrable f μ) (hs : Integrable score μ)
    (a b : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) {C M : ℝ}
    (hC : 0 ≤ C) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x)
    (hgood : ∀ x ∉ bad, ‖v x‖ ≤ a x + b x)
    (herr : ∀ x ∈ bad, ‖v x‖ ≤ C) (hscore : ∀ᵐ z ∂μ, |score z| ≤ M) :
    ‖(∫ z, v z ∂μ) - (∫ z, (score z - ∫ y, score y ∂μ) • f z ∂μ)‖ ≤
      (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + C * (μ bad).toReal +
        2 * M * ∫ z, ‖f z‖ ∂μ :=
  (norm_sub_le _ _).trans (add_le_add
    (integral_good_bad_bound μ hbad v hv a b ha hb hC ha₀ hb₀ hgood herr)
    (covariance_term_bound μ score f hs hf hscore))

end SigmaModel.SpinContraction
