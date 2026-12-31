module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cumulant algebra for the two conditional chart expansions, L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

theorem second_moment_shift [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun z => f z^2) μ) (a : ℝ) :
    (∫ z, (a-f z)^2 ∂μ) - (∫ z, a-f z ∂μ)^2 =
      (∫ z, f z^2 ∂μ) - (∫ z, f z ∂μ)^2 := by
  have he (z : Ω) : (a-f z)^2 = a^2 - 2*a*f z + f z^2 := by ring
  simp_rw [he]
  have hi : Integrable (fun z => a^2 - 2*a*f z) μ :=
    (integrable_const _).sub (hf.const_mul _)
  rw [integral_add hi hf₂,
    integral_sub (integrable_const _) (hf.const_mul _), integral_const_mul,
    integral_sub (integrable_const _) hf]
  simp
  ring

theorem cumulant_comparison [IsProbabilityMeasure μ]
    (P₂ P₄ C₂ C₄ : Ω → ℝ)
    (_hP₂ : Integrable P₂ μ) (hP₄ : Integrable P₄ μ)
    (hP₂₂ : Integrable (fun z => P₂ z^2) μ)
    (_hC₂ : Integrable C₂ μ) (hC₄ : Integrable C₄ μ)
    (hC₂₂ : Integrable (fun z => C₂ z^2) μ)
    (h₂ : (∫ z, P₂ z ∂μ) = ∫ z, C₂ z ∂μ)
    (h₄ : (∫ z, P₄ z + P₂ z^2/2 ∂μ) = ∫ z, C₄ z + C₂ z^2/2 ∂μ) :
    (-(∫ z, P₂ z ∂μ)) = -(∫ z, C₂ z ∂μ) ∧
    -(∫ z, P₄ z ∂μ) - ((∫ z, P₂ z^2 ∂μ) - (∫ z, P₂ z ∂μ)^2)/2 =
      -(∫ z, C₄ z ∂μ) - ((∫ z, C₂ z^2 ∂μ) - (∫ z, C₂ z ∂μ)^2)/2 := by
  rw [integral_add hP₄ (hP₂₂.div_const _), integral_add hC₄ (hC₂₂.div_const _),
    integral_div, integral_div] at h₄
  constructor
  · rw [h₂]
  · rw [h₂]
    linarith

end

end SigmaModel.DriftFoldedJets
