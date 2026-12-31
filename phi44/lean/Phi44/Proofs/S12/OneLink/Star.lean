module

public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith

/-!
# Elimination of one summation variable in the kernel estimates of Lemma 12.1

The estimates of the one link are sums over several sites of products of kernels `e^{-κ|x - y|}`. They are bounded by
eliminating the variables one by one: the sum over `w` of a product of two or three kernels centred at `c₁, c₂, c₃` is at
most a constant (uniform in the side of the torus) times a kernel in the mutual distances of the centres, with the rate
divided by `2` or `4`.
-/

open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The sum of one kernel is bounded uniformly in the side. -/
public theorem oneLink_star1 {κ : ℝ} (hκ : 0 < κ) (c : TorusSite N) :
    ∑ w, Real.exp (-κ * torusDist w c) ≤ coerciveExpMass κ := by
  simp_rw [coercive_dist_comm _ c]
  exact coercive_sum_exp κ hκ c

/-- The sum of a product of two kernels. -/
public theorem oneLink_star2 {κ : ℝ} (hκ : 0 < κ) (c₁ c₂ : TorusSite N) :
    ∑ w, Real.exp (-κ * torusDist w c₁) * Real.exp (-κ * torusDist w c₂) ≤
      coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist c₁ c₂) := by
  calc ∑ w, Real.exp (-κ * torusDist w c₁) * Real.exp (-κ * torusDist w c₂)
      ≤ ∑ w, Real.exp (-(κ / 2) * torusDist w c₁) * Real.exp (-(κ / 2) * torusDist c₁ c₂) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := coercive_dist_triangle c₁ w c₂
        rw [coercive_dist_comm c₁ w] at h1
        have h3 := coercive_dist_nonneg w c₁
        have h4 := coercive_dist_nonneg w c₂
        nlinarith [mul_le_mul_of_nonneg_left h1 hκ.le, mul_nonneg hκ.le h3, mul_nonneg hκ.le h4]
    _ = (∑ w, Real.exp (-(κ / 2) * torusDist w c₁)) * Real.exp (-(κ / 2) * torusDist c₁ c₂) := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (oneLink_star1 (by positivity) c₁) (Real.exp_nonneg _)

/-- The sum of a product of three kernels. -/
public theorem oneLink_star3 {κ : ℝ} (hκ : 0 < κ) (c₁ c₂ c₃ : TorusSite N) :
    ∑ w, Real.exp (-κ * torusDist w c₁) * Real.exp (-κ * torusDist w c₂) * Real.exp (-κ * torusDist w c₃) ≤
      coerciveExpMass (κ / 2) *
        Real.exp (-(κ / 4) * (torusDist c₁ c₂ + torusDist c₁ c₃ + torusDist c₂ c₃)) := by
  calc ∑ w, Real.exp (-κ * torusDist w c₁) * Real.exp (-κ * torusDist w c₂) * Real.exp (-κ * torusDist w c₃)
      ≤ ∑ w, Real.exp (-(κ / 2) * torusDist w c₁) *
          Real.exp (-(κ / 4) * (torusDist c₁ c₂ + torusDist c₁ c₃ + torusDist c₂ c₃)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h12 := coercive_dist_triangle c₁ w c₂
        have h13 := coercive_dist_triangle c₁ w c₃
        have h23 := coercive_dist_triangle c₂ w c₃
        rw [coercive_dist_comm c₁ w] at h12 h13
        rw [coercive_dist_comm c₂ w] at h23
        have h1 := coercive_dist_nonneg w c₁
        have h2 := coercive_dist_nonneg w c₂
        have h3 := coercive_dist_nonneg w c₃
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h12 h13) h23) hκ.le,
          mul_nonneg hκ.le h1, mul_nonneg hκ.le h2, mul_nonneg hκ.le h3]
    _ = (∑ w, Real.exp (-(κ / 2) * torusDist w c₁)) *
          Real.exp (-(κ / 4) * (torusDist c₁ c₂ + torusDist c₁ c₃ + torusDist c₂ c₃)) := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (oneLink_star1 (by positivity) c₁) (Real.exp_nonneg _)

end Phi44.Proofs
