module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The choice of `i₁` in Lemma 17.2

Paper `paper/phi44eps.tex`, line 6951: "Since `ρ_i = e^{-i} t ℓ'`, this gives (e.junc.sigma)." The number `i₁` is of the order `Λ + log t`, so that for `i > i₁` the factor `e^{-αi/16}` beats `e^{Λ/8} t^C`.
-/

public section

namespace Phi44Eps.Proofs.TestVector

/-- The fourth root of the minimum in the bound of `E[w ϑ_{i-1}]`, for `t = ρ/ℓ'` and `i₁ ≥ (3E+4)(Λ + log t)`. -/
theorem min_rpow_le {α t Λ E i i₁ : ℝ} (hα : 3 / 2 ≤ α) (hα2 : α ≤ 2) (ht : 1 ≤ t) (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hi₁ : (3 * E + 4) * (Λ + Real.log t) ≤ i₁) :
    min (t ^ (-(α / 2))) (Real.exp (Λ / 2) * t ^ E * (t * Real.exp (-(i - 1))) ^ (α / 4)) ^ (1 / 4 : ℝ) ≤ 2 * (t ^ (-(α / 8)) * Real.exp (-(α * max (i - i₁) 0 / 16))) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hT : 0 ≤ Real.log t := Real.log_nonneg ht
  have hm : 0 ≤ min (t ^ (-(α / 2))) (Real.exp (Λ / 2) * t ^ E * (t * Real.exp (-(i - 1))) ^ (α / 4)) := by positivity
  have e1 : (t ^ (-(α / 2))) ^ (1 / 4 : ℝ) = t ^ (-(α / 8)) := by
    rw [← Real.rpow_mul ht0.le]
    congr 1
    ring
  have hp : 0 < t ^ (-(α / 8)) := Real.rpow_pos_of_pos ht0 _
  rcases le_total i i₁ with h | h
  · rw [max_eq_right (by linarith), mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    refine (Real.rpow_le_rpow hm (min_le_left _ _) (by norm_num)).trans ?_
    rw [e1]
    linarith
  · rw [max_eq_left (by linarith)]
    refine (Real.rpow_le_rpow hm (min_le_right _ _) (by norm_num)).trans ?_
    set T := Real.log t with hTdef
    have hte : t = Real.exp T := (Real.exp_log ht0).symm
    have e2 : (Real.exp (Λ / 2) * t ^ E * (t * Real.exp (-(i - 1))) ^ (α / 4)) ^ (1 / 4 : ℝ) = Real.exp (Λ / 8 + E * T / 4 + α / 16 * (T - (i - 1))) := by
      rw [hte]
      simp only [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    have e3 : 2 * (t ^ (-(α / 8)) * Real.exp (-(α * (i - i₁) / 16))) = Real.exp (Real.log 2 + (-(α * T / 8) - α * (i - i₁) / 16)) := by
      rw [Real.exp_add, Real.exp_log two_pos, hte, ← Real.exp_mul, ← Real.exp_add]
      congr 2
      ring
    rw [e2, e3, Real.exp_le_exp]
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h0 : 0 ≤ (3 * E + 4) * (Λ + T) := by positivity
    have h2 : 3 / 2 * ((3 * E + 4) * (Λ + T)) ≤ α * i₁ := mul_le_mul hα hi₁ h0 (by linarith)
    have h3 : 0 ≤ E * Λ := by positivity
    have h4 : 0 ≤ E * T := by positivity
    have h5 : α * T ≤ 2 * T := mul_le_mul_of_nonneg_right hα2 hT
    nlinarith

end Phi44Eps.Proofs.TestVector
