module

public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Tactic.Linarith

/-!
# Envelope estimates for the bounds at every field

The exponential triangle estimate gives the entrywise decay at paper line 889.
The growing envelope also dominates the ordinary envelope (line 893).
-/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {k : ℕ}

public theorem convex_env_le (r : ℝ) (xs : Fin k → TorusSite N) {w v : TorusField N}
    (hw : ∀ x, w x ≤ v x) : env r w xs ≤ env r v xs :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw x) (Real.exp_nonneg _)

public theorem convex_env_nonneg (r : ℝ) (xs : Fin k → TorusSite N) :
    0 ≤ env r 1 xs :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Real.exp_nonneg _)

public theorem convex_envGrowth_le (r : ℝ) (xs : Fin k → TorusSite N) (z : TorusField N)
    {w v : TorusField N} (hw : ∀ x, w x ≤ v x) :
    envGrowth r w xs z ≤ envGrowth r v xs z :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw x) (Real.exp_nonneg _))
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

public theorem convex_env_le_growth (r : ℝ) (xs : Fin k → TorusSite N) (z : TorusField N) :
    env r 1 xs ≤ envGrowth r 1 xs z := by
  apply Finset.sum_le_sum
  intro x _
  refine le_mul_of_one_le_right (mul_nonneg zero_le_one (Real.exp_nonneg _)) ?_
  have hself : torusDist x x = 0 := by simp [torusDist, cdist]
  calc
    1 ≤ Real.exp (-r * torusDist x x + |z x|) := by
      rw [hself, mul_zero, zero_add]
      exact Real.one_le_exp (abs_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |z u|))
      (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ _)

public theorem convex_growth_zero_le (r : ℝ) (hr : 0 < r) (xs : Fin k → TorusSite N) :
    envGrowth r 1 xs 0 ≤ convexExpMass r * env r 1 xs := by
  unfold envGrowth env
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [Pi.zero_apply, abs_zero, add_zero, Pi.one_apply, one_mul]
  rw [mul_comm (convexExpMass r)]
  exact mul_le_mul_of_nonneg_left (convex_sum_exp r hr x) (Real.exp_nonneg _)

public theorem convex_env_pair (r : ℝ) (hr : 0 < r) (x y : TorusSite N) :
    env r 1 ![x, y] ≤ convexExpMass (r / 2) * Real.exp (-r * torusDist x y / 2) := by
  unfold env
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply, one_mul]
  calc
    _ ≤ ∑ u, Real.exp (-(r / 2) * torusDist x u) * Real.exp (-r * torusDist x y / 2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Real.exp_add, torusDist_comm x u]
      apply Real.exp_le_exp.mpr
      have h := convex_dist_triangle x u y
      rw [torusDist_comm x u] at h
      have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ r / 2 by positivity)
      have h₂ := mul_nonneg (show 0 ≤ r / 2 by positivity) (show 0 ≤ torusDist u y from Real.sqrt_nonneg _)
      linarith only [h₁, h₂]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (convex_sum_exp _ (by positivity) x) (Real.exp_nonneg _)

end Phi44.Proofs
