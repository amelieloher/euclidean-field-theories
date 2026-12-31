module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# l.localmatrix: two numerical bounds

`C₀ β^{-a} (log β)^{10} ≤ |C₀| (a/10)^{-10}` for `β ≥ 1` (the terms `E_X`, x.omission), and
`β e^{-a(L-4)} ≤ e^{4a}(|A| + B/a)` if `β ≤ A + B log L` (s.side: `β_m ≤ 2β_* + 2κ log b + 2κ log L`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

theorem pow_log_le {a β C₀ : ℝ} (ha : 0 < a) (hβ : 1 ≤ β) :
    C₀ * β ^ (-a) * Real.log β ^ (10 : ℝ) ≤ |C₀| / (a / 10) ^ (10 : ℝ) := by
  have hβ0 : 0 < β := by linarith
  have hl : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hε : 0 < a / 10 := by positivity
  have h1 : Real.log β ≤ β ^ (a / 10) / (a / 10) := Real.log_le_rpow_div hβ0.le hε
  have h2 : Real.log β ^ (10 : ℝ) ≤ (β ^ (a / 10) / (a / 10)) ^ (10 : ℝ) :=
    Real.rpow_le_rpow hl h1 (by norm_num)
  have h3 : (β ^ (a / 10) / (a / 10)) ^ (10 : ℝ) = β ^ a / (a / 10) ^ (10 : ℝ) := by
    rw [Real.div_rpow (by positivity) hε.le, ← Real.rpow_mul hβ0.le]
    congr 2
    ring
  have hb : 0 ≤ β ^ (-a) := Real.rpow_nonneg hβ0.le _
  have hpos : 0 < (a / 10) ^ (10 : ℝ) := Real.rpow_pos_of_pos hε _
  calc C₀ * β ^ (-a) * Real.log β ^ (10 : ℝ) ≤ |C₀| * β ^ (-a) * Real.log β ^ (10 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hb)
          (Real.rpow_nonneg hl _)
    _ ≤ |C₀| * β ^ (-a) * (β ^ a / (a / 10) ^ (10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h3 ▸ h2) (mul_nonneg (abs_nonneg _) hb)
    _ = |C₀| / (a / 10) ^ (10 : ℝ) := by
        rw [Real.rpow_neg hβ0.le]
        have : β ^ a ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
        field_simp

theorem side_exp_le {a A B β L : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hβ : β ≤ A + B * Real.log L) :
    β * Real.exp (-(a * (L - 4))) ≤ Real.exp (4 * a) * (|A| + B / a) := by
  have hL0 : 0 < L := by linarith
  have hE0 : 0 < Real.exp (-(a * L)) := Real.exp_pos _
  have hE1 : Real.exp (-(a * L)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hx : Real.exp (-(a * L)) * Real.exp (a * L) = 1 := by rw [← Real.exp_add]; simp
  have hLe : L * Real.exp (-(a * L)) ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    have := Real.add_one_le_exp (a * L)
    nlinarith
  have h1 : β * Real.exp (-(a * L)) ≤ |A| + B / a := by
    calc β * Real.exp (-(a * L)) ≤ (A + B * Real.log L) * Real.exp (-(a * L)) :=
          mul_le_mul_of_nonneg_right hβ hE0.le
      _ = A * Real.exp (-(a * L)) + B * (Real.log L * Real.exp (-(a * L))) := by ring
      _ ≤ |A| * 1 + B * (1 / a) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hB)
          · exact (mul_le_mul_of_nonneg_right (le_abs_self A) hE0.le).trans
              (mul_le_mul_of_nonneg_left hE1 (abs_nonneg A))
          · exact (mul_le_mul_of_nonneg_right hlog hE0.le).trans hLe
      _ = |A| + B / a := by ring
  have e1 : Real.exp (-(a * (L - 4))) = Real.exp (4 * a) * Real.exp (-(a * L)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (4 * a)).le
  linarith [this]

end YMFlow.M456.Proofs.LocalMatrix
