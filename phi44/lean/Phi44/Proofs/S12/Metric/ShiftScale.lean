module

public import Phi44.Proofs.S12.Metric.TerminalTransfer

/-!
# Adjusting the terminal shift coefficient

The variation bound uses the precision tolerance as its shift
parameter. At the tuned flow this tolerance is a multiple of the
coupling, so one enlarged coefficient can serve in both places.
-/

open Matrix Real Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Replace the precision tolerance by its coupling scale and
increase both appearances of the variation coefficient. -/
public theorem metric_shift_scale {N : ℕ} [NeZero N]
    {C D g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g)
    (H Q P : Matrix (TorusSite N) (TorusSite N) ℝ)
    (h : ∀ v : TorusField N, v ⬝ᵥ ((Q - P) *ᵥ v) ≤
      C * √(∑ x, v x ^ 2) *
        √(v ⬝ᵥ ((H + (C * (D * g)) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ v))) :
    ∀ v : TorusField N, v ⬝ᵥ ((Q - P) *ᵥ v) ≤ max C (C * D) * √(∑ x, v x ^ 2) *
      √(v ⬝ᵥ (H *ᵥ v) + max C (C * D) * g * ∑ x, v x ^ 2) := by
  intro v
  have hn : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp only [dotProduct, sq]
  have hC' : 0 ≤ max C (C * D) := hC.trans (le_max_left _ _)
  have hh := h v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hn'] at hh
  refine hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
    (sqrt_le_sqrt ?_) (sqrt_nonneg _) (by positivity))
  apply add_le_add_right
  rw [← mul_assoc C D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hg) hn

end Phi44.Proofs
