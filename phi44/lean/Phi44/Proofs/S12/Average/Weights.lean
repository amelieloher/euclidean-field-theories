module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial weights for Proposition 12.7

The fourth-power difference estimate in (4204) and the Cauchy–Schwarz
estimate for the mixed norm in Step 7, paper line 4290.
-/

namespace Phi44.Proofs.Average

private theorem abs_pow_four_sub {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (huv : |v - u| ≤ d) : |v ^ 4 - u ^ 4| ≤ 16 * d * (u ^ 3 + d ^ 3) := by
  have hvd : v ≤ u + d := by linarith only [(le_abs_self (v - u)).trans huv]
  have hsum : v + u ≤ 2 * (u + d) := by linarith only [hvd, hd]
  have hsq : v ^ 2 + u ^ 2 ≤ 2 * (u + d) ^ 2 := by
    have h₁ := pow_le_pow_left₀ hv hvd 2
    have h₂ := pow_le_pow_left₀ hu (le_add_of_nonneg_right hd) 2
    linarith only [h₁, h₂]
  have hfactor : |v ^ 4 - u ^ 4| = |v - u| * ((v + u) * (v ^ 2 + u ^ 2)) := by
    rw [show v ^ 4 - u ^ 4 = (v - u) * ((v + u) * (v ^ 2 + u ^ 2)) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (add_nonneg hv hu) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  have hcub : (u + d) ^ 3 ≤ 4 * (u ^ 3 + d ^ 3) := by
    nlinarith only [mul_nonneg (add_nonneg hu hd) (sq_nonneg (u - d))]
  rw [hfactor]
  calc
    _ ≤ d * (2 * (u + d) * (2 * (u + d) ^ 2)) := by
      exact mul_le_mul huv
        (mul_le_mul hsum hsq (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (by norm_num) (add_nonneg hu hd)))
        (mul_nonneg (add_nonneg hv hu) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hd
    _ = 4 * d * (u + d) ^ 3 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hcub (show 0 ≤ 4 * d by positivity)]

/-- The commutator with the positive-part polynomial weight. -/
public theorem quartic_weight_sub_le (t t' : ℝ) :
    |(max (t' - 1) 0) ^ 4 - (max (t - 1) 0) ^ 4| ≤
      16 * |t' - t| * ((max (t - 1) 0) ^ 3 + |t' - t| ^ 3) := by
  refine abs_pow_four_sub (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ?_
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (t' - 1) (t - 1) (0 : ℝ)

/-- The weighted Cauchy–Schwarz bound applied to one row of the mixed norm. -/
public theorem mixed_row_sq_le {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    (∑ i, a i) ^ 2 ≤ (∑ i, (w i)⁻¹ ^ 2) * ∑ i, (w i * a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (w i)⁻¹) (fun i => w i * a i)
  simpa only [← mul_assoc, inv_mul_cancel₀ (hw _).ne', one_mul] using h

end Phi44.Proofs.Average
