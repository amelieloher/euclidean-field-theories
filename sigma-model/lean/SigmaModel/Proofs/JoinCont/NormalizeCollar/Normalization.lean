module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Bounds for radial normalization in `JoinContNormalizeCollar` (P2:L4217) -/

public section

open Set Filter
open scoped Topology NNReal

namespace SigmaModel.JoinContNormalizeCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalization obeys a chord bound with only the first norm in the denominator. -/
theorem norm_normalize_sub_le {x y : E} (hx : x ≠ 0) :
    ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ 2 / ‖x‖ * ‖x - y‖ := by
  let N := NormedSpace.normalize (V := E)
  have hN : ‖N y‖ ≤ 1 := by
    by_cases hy : y = 0
    · subst y
      simp [N]
    · exact (NormedSpace.norm_normalize hy).le
  have e : ‖x‖ • (N x - N y) = (x - y) + (‖y‖ - ‖x‖) • N y := by
    rw [smul_sub, NormedSpace.norm_smul_normalize, sub_smul, ← add_sub_assoc]
    have h : ‖y‖ • N y = y := NormedSpace.norm_smul_normalize y
    rw [h, sub_add_cancel]
  have h := norm_add_le (x - y) ((‖y‖ - ‖x‖) • N y)
  rw [← e, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x)] at h
  have h' := (mul_le_mul_of_nonneg_left hN (abs_nonneg (‖y‖ - ‖x‖))).trans_eq
    (mul_one |‖y‖ - ‖x‖|)
  have ht := abs_norm_sub_norm_le y x
  rw [norm_sub_rev y x] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hx), mul_comm]
  linarith

/-- Away from zero, radial normalization has locally bounded Fréchet derivative. -/
theorem norm_fderiv_normalize_le {x : E} {r : ℝ} (hr : 0 < r) (hx : r < ‖x‖) :
    ‖fderiv ℝ NormedSpace.normalize x‖ ≤ 2 / r := by
  let L : ℝ≥0 := ⟨2 / r, by positivity⟩
  have hU : IsOpen {z : E | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hLip : LipschitzOnWith L NormedSpace.normalize {z : E | r < ‖z‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z _ => ?_
    change r < ‖y‖ at hy
    simp only [dist_eq_norm]
    exact (norm_normalize_sub_le (norm_pos_iff.mp (hr.trans hy))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hr hy.le)
        (norm_nonneg _))
  exact norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hLip

end SigmaModel.JoinContNormalizeCollar
