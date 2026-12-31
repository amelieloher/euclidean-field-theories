module

public import SigmaModel.Proofs.Mob.TrialGradient.Scales

/-! FieldValueGamma (L7959–L7964): convert the direction and Gram scales to
the inverse square of the rescaled side. -/

public section

namespace SigmaModel.FieldValueGamma

open Real

theorem error_scales {L m b : ℝ} (hL : 1 ≤ L) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hmesh : m ≤ L * b ^ (1 / 6 : ℝ)) :
    mobEpsilon b ≤ L ^ 2 / m ^ 2 ∧
      Real.sqrt (Real.log (2 * m)) / Real.sqrt b ≤ 2 * L ^ 3 / m ^ 2 := by
  have hb₀ : 0 < b := by linarith
  have hm₀ : 0 < m := by linarith
  have hpow : m ^ 2 ≤ L ^ 2 * b ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (L * b ^ (1 / 6 : ℝ)) ^ 2 := pow_le_pow_left₀ hm₀.le hmesh 2
      _ = _ := by
        rw [mul_pow, ← rpow_natCast (b ^ (1 / 6 : ℝ)) 2, ← rpow_mul hb₀.le]
        norm_num
  have he : 0 < b ^ (1 / 3 : ℝ) := rpow_pos_of_pos hb₀ _
  have hε : mobEpsilon b = (b ^ (1 / 3 : ℝ))⁻¹ := by
    rw [mobEpsilon, rpow_neg hb₀.le]
  have hεbound : mobEpsilon b ≤ L ^ 2 / m ^ 2 := by
    rw [hε, inv_eq_one_div, div_le_div_iff₀ he (sq_pos_of_pos hm₀), one_mul]
    exact hpow
  refine ⟨hεbound, ?_⟩
  have hlog0 : 0 ≤ log (2 * m) := log_nonneg (by linarith)
  have hlog : log (2 * m) ≤ (2 * L)^2 * b ^ (1 / 3 : ℝ) := by
    have h1 := log_le_sub_one_of_pos (show 0 < 2 * m by positivity)
    have h2 : m ≤ L * b ^ (1 / 3 : ℝ) :=
      hmesh.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hb (by norm_num)) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * L ≤ (2 * L)^2 by nlinarith) he.le]
  have hrel : Real.sqrt (log (2 * m)) / Real.sqrt b ≤ 2 * L * mobEpsilon b := by
    rw [div_le_iff₀ (sqrt_pos.mpr hb₀)]
    apply (sq_le_sq₀ (sqrt_nonneg _) (by unfold mobEpsilon; positivity)).mp
    rw [sq_sqrt hlog0, mul_pow, mul_pow, sq_sqrt hb₀.le]
    have he' : (mobEpsilon b) ^ 2 * b = b ^ (1 / 3 : ℝ) := by
      unfold mobEpsilon
      rw [← rpow_natCast (b ^ (-(1 / 3 : ℝ))) 2, ← rpow_mul hb₀.le]
      calc
        _ = b ^ (-(1 / 3 : ℝ) * (2 : ℕ)) * b ^ (1 : ℝ) := by rw [rpow_one]
        _ = _ := by rw [← rpow_add hb₀]; norm_num
    rw [mul_assoc, he']
    exact hlog
  exact hrel.trans ((mul_le_mul_of_nonneg_left hεbound (by linarith)).trans_eq (by ring))

end SigmaModel.FieldValueGamma
