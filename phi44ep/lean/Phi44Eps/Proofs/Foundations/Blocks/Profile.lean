module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The function `exp (-u²/2) cosh u`

`profile u = exp (-u²/2) cosh u` is `1 - u⁴/12 + O(u⁶)` at zero and at most `exp (-c min (u⁴, u²))` everywhere.
-/

public section

namespace Phi44Eps.Proofs.Blocks

/-- `exp (-u²/2) cosh u`, the weight of one sign after the Gaussian linearisation. -/
@[expose] noncomputable def profile (u : ℝ) : ℝ := Real.exp (-(u ^ 2 / 2)) * Real.cosh u

theorem profile_pos (u : ℝ) : 0 < profile u := mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem continuous_profile : Continuous profile := by unfold profile; fun_prop

/-- The terms of order four differ by `u⁴/12`, and all other terms of the series have the right sign. -/
private theorem cosh_add_le (u : ℝ) : Real.cosh u + u ^ 4 / 12 ≤ Real.exp (u ^ 2 / 2) := by
  have h1 : HasSum (fun n : ℕ => (u ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Real.exp (u ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (u ^ 2 / 2)
  have h := le_hasSum (h1.sub (Real.hasSum_cosh u)) 2 fun n _ => by
    rw [sub_nonneg, div_pow, ← pow_mul, div_div]
    have : (2 : ℝ) ^ n * n.factorial ≤ (2 * n).factorial := by exact_mod_cast Nat.two_pow_mul_factorial_le_factorial_two_mul n
    have h0 : (0 : ℝ) < 2 ^ n * n.factorial := by positivity
    exact div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) h0 this
  norm_num [Nat.factorial] at h
  linarith

/-- The expansion at zero. -/
theorem abs_profile_sub_le {u : ℝ} (hu : |u| ≤ 1) : |profile u - 1 + Real.exp (-(u ^ 2 / 2)) * (u ^ 4 / 12)| ≤ u ^ 6 := by
  have h6 : |u| ^ 6 = u ^ 6 := Even.pow_abs (by decide) u
  have h1 := Real.exp_bound hu (n := 6) (by norm_num)
  have h2 := Real.exp_bound (x := -u) (by rwa [abs_neg]) (n := 6) (by norm_num)
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg u) hu
  have h3 := Real.exp_bound (x := u ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith) (n := 3) (by norm_num)
  rw [abs_neg, h6] at h2
  rw [h6] at h1
  rw [abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at h3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3
  have h0 : 0 ≤ u ^ 6 := by rw [← h6]; positivity
  have hd : |Real.cosh u - Real.exp (u ^ 2 / 2) + u ^ 4 / 12| ≤ u ^ 6 := by
    rw [Real.cosh_eq]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have he : profile u - 1 + Real.exp (-(u ^ 2 / 2)) * (u ^ 4 / 12) = Real.exp (-(u ^ 2 / 2)) * (Real.cosh u - Real.exp (u ^ 2 / 2) + u ^ 4 / 12) := by
    have : Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2) = 1 := by rw [← Real.exp_add]; simp
    rw [profile]
    linear_combination this
  rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [sq_nonneg u]))).trans hd

/-- The upper bound: quartic decay for bounded `u`, Gaussian decay for large `u`. -/
theorem exists_profile_le : ∃ c : ℝ, 0 < c ∧ ∀ u, profile u ≤ Real.exp (-(c * min (u ^ 4) (u ^ 2))) := by
  refine ⟨Real.exp (-8) / 12, by positivity, fun u => ?_⟩
  have hc : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h4 : 0 ≤ u ^ 4 := by positivity
  rcases le_total |u| 4 with hu | hu
  · have hu2 : u ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have h1 : profile u ≤ 1 - Real.exp (-(u ^ 2 / 2)) * (u ^ 4 / 12) := by
      have h2 := mul_le_mul_of_nonneg_left (cosh_add_le u) (Real.exp_pos (-(u ^ 2 / 2))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      rw [profile]
      linarith
    have h3 : Real.exp (-8) ≤ Real.exp (-(u ^ 2 / 2)) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-8) / 12 * min (u ^ 4) (u ^ 2) ≤ Real.exp (-(u ^ 2 / 2)) * (u ^ 4 / 12) :=
      calc Real.exp (-8) / 12 * min (u ^ 4) (u ^ 2) ≤ Real.exp (-8) / 12 * u ^ 4 := by gcongr; exact min_le_left _ _
        _ = Real.exp (-8) * (u ^ 4 / 12) := by ring
        _ ≤ _ := by gcongr
    linarith [Real.add_one_le_exp (-(Real.exp (-8) / 12 * min (u ^ 4) (u ^ 2)))]
  · have h1 : Real.cosh u ≤ Real.exp |u| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_le_exp.2 (show -|u| ≤ |u| by linarith [abs_nonneg u])]
    have h2 : profile u ≤ Real.exp (-(u ^ 2 / 2) + |u|) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h3 : Real.exp (-8) / 12 * min (u ^ 4) (u ^ 2) ≤ 1 / 12 * u ^ 2 := by
      gcongr
      exact min_le_right _ _
    nlinarith [sq_abs u]

end Phi44Eps.Proofs.Blocks
