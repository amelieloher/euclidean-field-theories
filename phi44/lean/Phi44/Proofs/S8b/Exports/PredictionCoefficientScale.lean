module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Scale bounds for the projected prediction coefficient

The signal variance gives the low-momentum bound, while the
infrared and alias bounds give the high-momentum decay, paper line 2682.
-/

namespace Phi44.Proofs

/-- Scalar inequalities for the coefficient of the selected wave. -/
public theorem exports_prediction_coefficient_scale {s p f B X Y A : ℝ}
    (hs : 0 < s) (hX : 0 ≤ X) (hY : 0 < Y) (hB : B ∈ Set.Icc (3 / 4 : ℝ) 1) (hA : 0 ≤ A)
    (hvar : (s⁻¹ * f * B) ^ 2 * X ≤ Y) (hInv : Y⁻¹ ≤ A) :
    let c := |f| * B * X / (s * Y)
    ((1 / 16 : ℝ) ≤ |f| → c ≤ 32 * s) ∧
    (0 < p → |f| ≤ 8 / (s * p) → Real.sqrt X ≤ Real.pi / (2 * p) →
      c ≤ (4 * Real.pi * A) * Real.sqrt X * (s * p)⁻¹ ^ 2) := by
  intro c
  have hB₀ : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans hB.1
  constructor
  · intro hf
    have hfb : (1 / 32 : ℝ) ≤ |f| * B := by
      have hh := mul_le_mul hf hB.1 (by norm_num : (0 : ℝ) ≤ 3 / 4) (abs_nonneg f)
      linarith only [hh]
    have hleft : (|f| * B) ^ 2 * X ≤ s ^ 2 * Y := by
      have h := mul_le_mul_of_nonneg_left hvar (sq_nonneg s)
      have he : s ^ 2 * ((s⁻¹ * f * B) ^ 2 * X) = (|f| * B) ^ 2 * X := by
        rw [mul_pow |f|, sq_abs]
        field_simp [hs.ne']
      rw [he] at h
      exact h
    have hh := mul_le_mul_of_nonneg_right hfb (mul_nonneg (mul_nonneg (abs_nonneg f) hB₀) hX)
    have h := mul_le_mul_of_nonneg_left hleft (by norm_num : (0 : ℝ) ≤ 32)
    apply (div_le_iff₀ (mul_pos hs hY)).mpr
    change |f| * B * X ≤ 32 * s * (s * Y)
    nlinarith only [hh, h]
  · intro hp hf hIR
    have hS : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
    have hIR' : X ≤ (Real.pi / (2 * p)) * Real.sqrt X := by
      conv_lhs => rw [← hS, pow_two]
      exact mul_le_mul_of_nonneg_right hIR (Real.sqrt_nonneg _)
    have hb' : |f| * B ≤ 8 / (s * p) :=
      (mul_le_of_le_one_right (abs_nonneg _) hB.2).trans hf
    have hh := mul_le_mul hb' hIR' hX (by positivity : 0 ≤ 8 / (s * p))
    have hC : c = (s⁻¹ * Y⁻¹) * (|f| * B * X) := by
      unfold c
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hC]
    calc
      _ ≤ (s⁻¹ * A) * ((8 / (s * p)) * (Real.pi / (2 * p) * Real.sqrt X)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hInv (by positivity)) hh (by positivity) (by positivity)
      _ = _ := by
        field_simp [hs.ne', hp.ne']
        ring

end Phi44.Proofs
