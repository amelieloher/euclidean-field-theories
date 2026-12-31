module

public import SigmaModel.Statements.FieldLimit.PathRates

/-! Fourier cutoff scales for L8299–L8305. -/

public section

namespace SigmaModel.SobolevCoupling

theorem cutoff_scale_one {r B : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) :
    1 ≤ fieldMin r B :=
  le_min hr (Real.one_le_rpow hB (by norm_num))

theorem cutoff_exponent {ε : ℝ} (hε : 0 < ε) :
    0 < min 1 ε / 2 ∧ min 1 ε / 2 < 1 ∧ min 1 ε / 2 ≤ ε := by
  have h₁ := min_le_left (1 : ℝ) ε
  have h₂ := min_le_right (1 : ℝ) ε
  have h₃ : 0 < min 1 ε := lt_min (by norm_num) hε
  constructor
  · linarith
  constructor <;> linarith

theorem tail_factor {m ε : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) :
    (m ^ (1 / 4096 : ℝ)) ^ (min 1 ε / 2 - ε) ≤ m ^ (-(min 1 ε / 16384)) := by
  rw [← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hm
  have := min_le_right (1 : ℝ) ε
  have := (cutoff_exponent hε).1
  linarith

theorem mode_factor {m ε C : ℝ} (hm : 1 ≤ m) (hC : 1 ≤ C) (k : ℕ)
    (hk : (k : ℝ) ≤ C * (m ^ (1 / 4096 : ℝ)) ^ 2) :
    (m ^ (1 / 4096 : ℝ)) ^ 10 * (k : ℝ) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ)) ≤
      C ^ (5 / 4 : ℝ) * m ^ (-(min 1 ε / 16384)) := by
  have hm0 : 0 < m := by linarith
  have hC0 : 0 ≤ C := by linarith
  let Λ := m ^ (1 / 4096 : ℝ)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hm0 _
  calc
    Λ ^ 10 * (k : ℝ) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ))
        ≤ Λ ^ 10 * (C * Λ ^ 2) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ)) := by
      gcongr
    _ = C ^ (5 / 4 : ℝ) * m ^ (-(7 / 8192 : ℝ)) := by
      rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_natCast Λ 2,
        ← Real.rpow_mul hΛ.le, ← Real.rpow_natCast Λ 10]
      dsimp [Λ]
      rw [← Real.rpow_mul hm0.le, ← Real.rpow_mul hm0.le]
      rw [mul_left_comm (m ^ _) (C ^ _), mul_assoc, ← Real.rpow_add hm0,
        ← Real.rpow_add hm0]
      congr 2
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hC0 _)
      apply Real.rpow_le_rpow_of_exponent_le hm
      have := min_le_left (1 : ℝ) ε
      linarith

end SigmaModel.SobolevCoupling
