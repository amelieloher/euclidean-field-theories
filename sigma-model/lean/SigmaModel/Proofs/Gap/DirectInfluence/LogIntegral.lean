module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing the logarithms of two integrals

A general lemma for `GapDirectInfluence` (P2:L5780–5781).
-/

public section

open MeasureTheory

namespace SigmaModel.GapDirectInfluence

/-- The logarithm of an integral, for two integrands with ratio in a fixed window. -/
theorem log_integral_sub_mem {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f g : Z → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : 0 < ∫ z, f z ∂μ) (hg0 : 0 < ∫ z, g z ∂μ) (l u : ℝ)
    (hl : ∀ z, Real.exp l * g z ≤ f z) (hu : ∀ z, f z ≤ Real.exp u * g z) :
    l ≤ Real.log (∫ z, f z ∂μ) - Real.log (∫ z, g z ∂μ) ∧
      Real.log (∫ z, f z ∂μ) - Real.log (∫ z, g z ∂μ) ≤ u := by
  have h1 : Real.exp l * ∫ z, g z ∂μ ≤ ∫ z, f z ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hg.const_mul _) hf hl
  have h2 : ∫ z, f z ∂μ ≤ Real.exp u * ∫ z, g z ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hf (hg.const_mul _) hu
  have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) hg0) h1
  have h4 := Real.log_le_log hf0 h2
  rw [Real.log_mul (Real.exp_pos _).ne' hg0.ne', Real.log_exp] at h3 h4
  constructor <;> linarith

end SigmaModel.GapDirectInfluence
