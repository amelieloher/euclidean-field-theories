module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sec11.Derivative.UnitsIntegral

/-! # Gaussian domination of a normalized integral in physical units -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- A parabolic upper envelope controls the normalized integral, with the
factor R² accounting for the area in the reference units. -/
public theorem normalized_gaussian_upper {R A c V B : ℝ} (hR : 0 < R)
    (hA : 1 ≤ A) (hc : 0 < c) {F : Plane → ℝ}
    (hF : ∀ x, F (R • x) - B ≤ A * (V - c * ‖x‖ ^ 2)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (F z))) / ENNReal.ofReal (Real.exp B) ≤
      ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (Real.exp (A * V)) *
        ENNReal.ofReal (∫ x : Plane, Real.exp (-c * ‖x‖ ^ 2)) := by
  let f (z : Plane) := ENNReal.ofReal (Real.exp (B + (A * V - c * ‖R⁻¹ • z‖ ^ 2)))
  have hmf : Measurable f := by unfold f; fun_prop
  have hp := Real.exp_pos B
  have hle (z : Plane) : ENNReal.ofReal (Real.exp (F z)) ≤ f z := by
    have H := hF (R⁻¹ • z)
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at H
    unfold f
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_right hA (show 0 ≤ c * ‖R⁻¹ • z‖ ^ 2 by positivity)
    linarith only [H, hh]
  refine (ENNReal.div_le_div_right (lintegral_mono hle) _).trans ?_
  rw [plane_lintegral_rescale hR hmf]
  have hpoint (x : Plane) : f (R • x) =
      ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (A * V)) *
        ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) := by
    unfold f
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    simp only [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [neg_mul, mul_assoc]
  simp_rw [hpoint]
  have hg : Measurable (fun x : Plane => ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) := by
    fun_prop
  rw [lintegral_const_mul _ hg]
  let I := ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))
  have hI : I = ENNReal.ofReal (∫ x : Plane, Real.exp (-c * ‖x‖ ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal (Foundations.HeightHeat.integrable_gaussian hc)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  let U := ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (Real.exp (A * V)) * I
  let E := ENNReal.ofReal (Real.exp B)
  calc
    _ = (U * E) / E := by congr 1; dsimp [U, E, I]; ac_rfl
    _ = U := by
      rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, ENNReal.div_self
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, mul_one]
    _ ≤ _ := by dsimp only [U]; rw [hI]

end KPZ.DerivativeProof
