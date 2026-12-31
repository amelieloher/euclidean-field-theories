module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary inequalities for `CalProductLag`, P2:L5104–5108

Choice of a logarithmic lag, and bounds for logarithms and exponentials.
-/

public section

namespace SigmaModel.CalProductLag

/-- A lag coefficient which absorbs the growth of the logarithm over the lag itself. -/
theorem exists_lag {B K : ℝ} (hB : 0 < B) (hK : 0 ≤ K) :
    ∃ Λ : ℝ, 0 < Λ ∧ B * (1 + Real.log (1 + K * (Λ + 1))) ≤ Λ := by
  have hlK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  set Λ : ℝ := 2 * (B * (1 + Real.log (1 + K))) + 4 * B ^ 2 + 1 with hΛ
  have hΛpos : 0 < Λ := by positivity
  refine ⟨Λ, hΛpos, ?_⟩
  have hsplit : Real.log (1 + K * (Λ + 1)) ≤ Real.log (1 + K) + Real.log (1 + Λ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hroot : Real.log (1 + Λ) ≤ 2 * Real.sqrt (1 + Λ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < 1 + Λ by positivity))
    rw [Real.log_sqrt (by positivity)] at h
    linarith
  have hsq : Real.sqrt (1 + Λ) ^ 2 = 1 + Λ := Real.sq_sqrt (by positivity)
  have hmean : B * (2 * Real.sqrt (1 + Λ)) ≤ (1 + Λ) / 2 + 2 * B ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (1 + Λ) - 2 * B)]
  have h := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add_right hroot _)) hB.le
  nlinarith

/-- The logarithmic scale is at most a multiple of the square root. -/
theorem log_two_add_le {b : ℝ} (hb : 1 ≤ b) : Real.log (2 + b) ≤ 4 * Real.sqrt b := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < 2 + b by linarith))
  rw [Real.log_sqrt (by linarith)] at h
  have h2 : Real.sqrt (2 + b) ≤ 2 * Real.sqrt b := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  linarith

/-- The logarithm near one. -/
theorem abs_log_le_two_mul {z : ℝ} (hz : 0 < z) (h : |1 - z| ≤ 1 / 2) :
    |Real.log z| ≤ 2 * |1 - z| := by
  have hlow : 1 / 2 ≤ z := by linarith [(abs_le.mp h).2]
  have h1 := Real.log_le_sub_one_of_pos hz
  have h2 := Real.one_sub_inv_le_log_of_pos hz
  have h3 : z⁻¹ - 1 ≤ 2 * |1 - z| := by
    have he : z⁻¹ - 1 = (1 - z) / z := by field_simp
    rw [he, div_le_iff₀ hz]
    nlinarith [le_abs_self (1 - z), abs_nonneg (1 - z)]
  rw [abs_le]
  exact ⟨by linarith, by linarith [neg_le_abs (1 - z), abs_nonneg (1 - z)]⟩

/-- A difference of logarithms of two comparable numbers. -/
theorem abs_log_sub_log_le {x y Θ : ℝ} (hx : 0 < x) (hy : 0 < y) (hΘ : 1 ≤ Θ)
    (h : y ≤ Θ * x) : |Real.log x - Real.log y| ≤ Θ * |x - y| / y := by
  have h1 : Real.log x - Real.log y ≤ (x - y) / y := by
    have := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at this
    rwa [sub_div, div_self hy.ne']
  have h2 : Real.log y - Real.log x ≤ (y - x) / x := by
    have := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at this
    rwa [sub_div, div_self hx.ne']
  rw [abs_le]
  constructor
  · have h3 : (y - x) / x ≤ Θ * |x - y| / y := by
      rw [div_le_div_iff₀ hx hy]
      calc (y - x) * y ≤ |x - y| * y := by
            exact mul_le_mul_of_nonneg_right (abs_sub_comm x y ▸ le_abs_self _) hy.le
        _ ≤ |x - y| * (Θ * x) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = Θ * |x - y| * x := by ring
    linarith
  · refine h1.trans (div_le_div_of_nonneg_right ?_ hy.le)
    exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hΘ)

/-- The exponential near zero, without a restriction on the argument. -/
theorem abs_exp_sub_one_le_mul_exp (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    have h := Real.add_one_le_exp x
    have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- A bound of one step iterates to a linear bound. -/
theorem abs_sub_le_mul_of_steps {b : ℤ → ℝ} {J : ℕ} {K : ℝ}
    (h : ∀ k < J, |b (k + 1 : ℕ) - b k| ≤ K) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) :
    |b j - b i| ≤ K * ((j - i : ℕ) : ℝ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    have h3 := abs_sub_le (b (j + 1 : ℕ)) (b j) (b i)
    rw [Nat.succ_sub hij, Nat.cast_succ (j - i)]
    linarith

end SigmaModel.CalProductLag
