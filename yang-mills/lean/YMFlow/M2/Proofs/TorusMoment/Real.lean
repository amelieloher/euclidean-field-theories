module

public import YMFlow.M2.Proofs.TorusMoment.Moment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real estimates for the constants of l.torusmoment
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

theorem log_pow14_le {β : ℝ} (hβ : 1 ≤ β) : Real.log β ^ 14 ≤ 14 ^ 14 * β := by
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 ≤ Real.log β := Real.log_nonneg hβ
  set y := β ^ ((1 : ℝ) / 14)
  have hy : 0 < y := Real.rpow_pos_of_pos hβ0 _
  have h1 : Real.log β = 14 * Real.log y := by
    rw [Real.log_rpow hβ0]; ring
  have h2 : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
  have h3 : Real.log β ≤ 14 * y := by rw [h1]; linarith
  have h4 : y ^ 14 = β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    norm_num
  calc Real.log β ^ 14 ≤ (14 * y) ^ 14 := pow_le_pow_left₀ hl0 h3 14
    _ = 14 ^ 14 * β := by rw [mul_pow, h4]

theorem rpow_neg_le_one {β c : ℝ} (hβ : 1 ≤ β) (hc : 0 ≤ c) : β ^ (-c) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hβ (by linarith)

/-- `P² e^{-cP/(20 l)} ≤ (3200 l²/c²) e^{-cP/(40 l)}`. -/
theorem sq_exp_le {c l P : ℝ} (hc : 0 < c) (hl : 0 < l) (hP : 0 ≤ P) :
    P ^ 2 * Real.exp (-(c * P / (20 * l))) ≤ 3200 * l ^ 2 / c ^ 2 * Real.exp (-(c * P / (40 * l))) := by
  have hν : 0 < c / (20 * l) := by positivity
  have h := sq_le_exp (c / (20 * l)) P hν hP
  have e1 : 8 / (c / (20 * l)) ^ 2 = 3200 * l ^ 2 / c ^ 2 := by field_simp; ring
  rw [e1] at h
  have e2 : Real.exp (c / (20 * l) * P / 2) * Real.exp (-(c * P / (20 * l))) =
      Real.exp (-(c * P / (40 * l))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc P ^ 2 * Real.exp (-(c * P / (20 * l)))
      ≤ 3200 * l ^ 2 / c ^ 2 * Real.exp (c / (20 * l) * P / 2) * Real.exp (-(c * P / (20 * l))) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, e2]

theorem exp_mono_ratio {c P l l' : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hl : 0 < l) (hll : l ≤ l') :
    Real.exp (-(c * P / l)) ≤ Real.exp (-(c * P / l')) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have : 0 ≤ c * P := by positivity
  gcongr

/-- `x^n e^{-x} ≤ n!` for `x ≥ 0`. -/
theorem pow_mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-x) ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h
  calc x ^ n * Real.exp (-x) ≤ Real.exp x * n.factorial * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = n.factorial := by
        rw [mul_comm (Real.exp x), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem log_sq_le {β : ℝ} (hβ : 1 ≤ β) : Real.log β ^ 2 ≤ 4 * β := by
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 ≤ Real.log β := Real.log_nonneg hβ
  set y := β ^ ((1 : ℝ) / 2)
  have hy : 0 < y := Real.rpow_pos_of_pos hβ0 _
  have h1 : Real.log β = 2 * Real.log y := by
    rw [Real.log_rpow hβ0]; ring
  have h2 : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
  have h3 : Real.log β ≤ 2 * y := by rw [h1]; linarith
  have h4 : y ^ 2 = β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    norm_num
  calc Real.log β ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hl0 h3 2
    _ = 4 * β := by rw [mul_pow, h4]; ring

end YMFlow.M2.Proofs.TorusMoment
