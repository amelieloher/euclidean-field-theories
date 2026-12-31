module

public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Tactic.Linarith

/-!
# Weighted rows in one RG step

The two-index envelope at twice the rate controls the weighted row norm at
the original rate (paper line 1657).
-/

open Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Summing over the envelope center and the second site preserves a
volume-independent constant in the weighted row bound. -/
public theorem stepA_weightedRow_le {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : ∀ x y, |F x y| ≤ ε * env (2 * r) 1 ![x, y]) (x : TorusSite N) :
    ∑ y, Real.exp (r * torusDist x y) * |F x y| ≤ (convexExpMass r) ^ 2 * ε := by
  have hmass : 0 ≤ convexExpMass r := (convexExpMass_pos hr).le
  calc
    _ ≤ ∑ y, ∑ z, ε * (Real.exp (-r * torusDist x z) * Real.exp (-r * torusDist z y)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ ≤ Real.exp (r * torusDist x y) * (ε * env (2 * r) 1 ![x, y]) :=
          mul_le_mul_of_nonneg_left (hF x y) (Real.exp_nonneg _)
        _ ≤ _ := by
          simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add, torusDist_comm z x]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε
          have h := mul_le_mul_of_nonneg_left (convex_dist_triangle x z y) hr.le
          linarith only [h]
    _ = ∑ z, (ε * Real.exp (-r * torusDist x z)) * ∑ y, Real.exp (-r * torusDist z y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ ≤ ∑ z, (ε * Real.exp (-r * torusDist x z)) * convexExpMass r := by
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (convex_sum_exp r hr z) (mul_nonneg hε (Real.exp_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      calc
        _ ≤ (ε * convexExpMass r) * convexExpMass r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (convex_sum_exp r hr x) hε) hmass
        _ = _ := by ring

end Phi44.Proofs
