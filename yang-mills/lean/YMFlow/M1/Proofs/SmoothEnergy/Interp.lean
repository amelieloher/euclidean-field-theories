module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# SmoothEnergy: interpolation between `L²` and `L^∞`

If `|f| ≤ M` with `M ≥ 1` and `‖f‖_{L²} ≤ X`, then `‖f‖_{L^D} ≤ M X^{2/D}` for `D ≥ 2`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lintegral_sq_le {f : α → ℝ} {X : ℝ} (hX : 0 ≤ X) (h2 : eLpNorm f 2 μ ≤ ENNReal.ofReal X) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (X ^ 2) := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (f := f) (p := 2) (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat] at h
  rw [h] at h2
  have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h3
  have : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [this, ENNReal.rpow_one] at h3
  refine h3.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hX (by norm_num), Real.rpow_two]

/-- Interpolation. -/
theorem eLpNorm_interp {f : α → ℝ} {M X D : ℝ} (hD : 2 ≤ D) (hM : 1 ≤ M) (hX : 0 ≤ X)
    (hf : ∀ x, |f x| ≤ M) (h2 : eLpNorm f 2 μ ≤ ENNReal.ofReal X) :
    eLpNorm f (ENNReal.ofReal D) μ ≤ ENNReal.ofReal (M * X ^ (2 / D)) := by
  have hD0 : 0 < D := by linarith
  have hne0 : ENNReal.ofReal D ≠ 0 := by simpa using hD0
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hD0.le]
  have hpt : ∀ x, ‖f x‖ₑ ^ D ≤ ENNReal.ofReal (M ^ (D - 2)) * ‖f x‖ₑ ^ (2 : ℝ) := by
    intro x
    have h1 : ‖f x‖ₑ ≤ ENNReal.ofReal M := by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hf x)
    have h4 : ‖f x‖ₑ ^ (D - 2) ≤ ENNReal.ofReal M ^ (D - 2) :=
      ENNReal.rpow_le_rpow h1 (by linarith)
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith)] at h4
    calc ‖f x‖ₑ ^ D = ‖f x‖ₑ ^ (D - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; congr 1; ring
      _ ≤ _ := mul_le_mul_left h4 _
  have hint : ∫⁻ x, ‖f x‖ₑ ^ D ∂μ ≤ ENNReal.ofReal (M ^ (D - 2) * X ^ 2) := by
    calc ∫⁻ x, ‖f x‖ₑ ^ D ∂μ ≤ ∫⁻ x, ENNReal.ofReal (M ^ (D - 2)) * ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (M ^ (D - 2)) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ (D - 2)) * ENNReal.ofReal (X ^ 2) :=
          mul_le_mul_right (lintegral_sq_le hX h2) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  have h5 := ENNReal.rpow_le_rpow hint (show (0 : ℝ) ≤ 1 / D by positivity)
  refine h5.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity [Real.rpow_nonneg (show 0 ≤ M by linarith) (D - 2)]) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (by positivity), ← Real.rpow_mul (by linarith),
    ← Real.rpow_natCast, ← Real.rpow_mul hX]
  have e1 : (D - 2) * (1 / D) ≤ 1 := by
    rw [mul_one_div, div_le_one hD0]; linarith
  have e2 : ((2 : ℕ) : ℝ) * (1 / D) = 2 / D := by push_cast; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hM e1) (Real.rpow_nonneg hX _)

theorem eLpNorm_two_le_of_lintegral {f : α → ℝ} {Y : ℝ} (hY : 0 ≤ Y)
    (h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (Y ^ 2)) : eLpNorm f 2 μ ≤ ENNReal.ofReal Y := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hY]

end YMFlow.M1.SmoothEnergy
