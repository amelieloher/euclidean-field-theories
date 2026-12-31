module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean monomial bound, P2:L5424. -/

public section

namespace SigmaModel.EntropyMoments

/-- Monomials are bounded by a power of the Euclidean norm. -/
theorem monomial_abs_le {D : Type*} [Fintype D] (a : D → ℕ) (x : EuclideanSpace ℝ D) :
    |∏ i, x i ^ a i| ≤ ‖x‖ ^ (∑ i, a i) := by
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) _)

end SigmaModel.EntropyMoments
