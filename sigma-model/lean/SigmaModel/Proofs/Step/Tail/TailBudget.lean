module

public import SigmaModel.Statements.Exp.Scales

/-! Absorption of polynomial strength and window factors into a Gaussian tail
(L1820–L1823). -/

public section

namespace SigmaModel.StepTail

/-- Absorb the polynomial factors in half of the available Gaussian exponent,
keeping the other half as a quantitative tail estimate. -/
theorem absorb_half_gaussian {X : StepData} {s a b : ℕ} {J A c d : ℝ}
    (h : X.IsLarge s J) (hA : 0 ≤ A) (hAJ : A ≤ J)
    (ha : a ≤ s) (hb : b ≤ s) (hc : J⁻¹ ≤ c) :
    A * X.big ^ a * X.b ^ b * Real.exp (-(c + d) * X.p ^ 2) ≤
      Real.exp (-d * X.p ^ 2) := by
  have hJ : 0 ≤ J := hA.trans hAJ
  have hbig := h.normal.big
  have hb₀ := h.normal.strength
  have hrate : Real.exp (-c * X.p ^ 2) ≤ Real.exp (-X.p ^ 2 / J) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg X.p)]
  have hsmall : A * X.big ^ a * X.b ^ b * Real.exp (-c * X.p ^ 2) ≤ 1 := by
    calc
      _ ≤ J * X.big ^ s * X.b ^ s * Real.exp (-X.p ^ 2 / J) := by
        gcongr
      _ ≤ 1 := h.gauss
  rw [show -(c + d) * X.p ^ 2 = -c * X.p ^ 2 + -d * X.p ^ 2 by ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) hsmall

open MeasureTheory

/-- Integrating a polynomial majorant on a fixed event needs only the weighted
probability estimate for that event. -/
theorem integrate_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (hS : MeasurableSet S) (f g : Ω → ℝ) (a b : ℝ)
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ) (ha : 0 ≤ a)
    (hfg : ∀ z ∈ S, f z ≤ a * g z)
    (hb : (∫ z in S, g z ∂μ) ≤ b) :
    (∫ z in S, f z ∂μ) ≤ a * b := by
  calc
    _ ≤ ∫ z in S, a * g z ∂μ := by
      apply integral_mono_ae hf (hg.const_mul a)
      exact (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall hfg)
    _ = a * ∫ z in S, g z ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb ha

end SigmaModel.StepTail
