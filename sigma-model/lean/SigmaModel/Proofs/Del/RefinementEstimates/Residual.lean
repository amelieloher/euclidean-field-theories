module

public import SigmaModel.Statements.Del.RefinementPieces

/-!
# DelRefinementEstimates: the discrete residual recurrence
The normal equation and one-block support of Q yield P2:L4436–4439.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact
open scoped Matrix

private theorem mulVec_row_bound {X Y : Type*} [Fintype Y] (K : Matrix X Y ℝ)
    (v : Y → ℝ) {b : ℝ} (hv : ∀ y, |v y| ≤ b) (x : X) :
    |(K *ᵥ v) x| ≤ (∑ y, |K x y|)*b := by
  unfold Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)

private theorem Q_apply_off {g : Grid} (φ : ℝ → ℝ) (x : g.X) (y : g.Y)
    (hy : y ≠ g.index x) : g.Q φ y x = 0 := by
  simp [Grid.Q, Grid.raw, Ne.symm hy]

private theorem Q_transpose_eval {g : Grid} (φ : ℝ → ℝ) (e : g.Y → ℝ) (x : g.X) :
    ((g.Q φ).transpose *ᵥ e) x = g.Q φ (g.index x) x * e (g.index x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_eq_single (g.index x)
    (fun y _ hy => by rw [Q_apply_off φ x y hy, zero_mul]) (by simp)

private theorem normal_residual {g : Grid} (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hP : g.A φ K * g.P φ K = (g.Q φ).transpose) :
    K * g.P φ K = (g.Q φ).transpose * (1-g.Q φ*g.P φ K) := by
  rw [Grid.A, Matrix.add_mul, Matrix.mul_assoc] at hP
  rw [Matrix.mul_sub, Matrix.mul_one]
  nth_rw 1 [← hP]
  rw [add_sub_cancel_right]

/-- The coarse residual enters the fine residual only through the weight of its parent. -/
theorem residual_step_local {g : Grid} (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) (J : Matrix g.Y g.Y ℝ) (u : g.X → ℝ) (v : g.Y → ℝ)
    {m q d e : ℝ}
    (hP : g.A φ K * g.P φ K = (g.Q φ).transpose)
    (hJ : ∀ y, ∑ z, |J y z - (if y = z then 1 else 0) +
      (g.Q φ*g.P φ K) y z| ≤ d)
    (hv : ∀ y, |v y| ≤ 1) (x : g.X) (hm : |(J *ᵥ v) (g.index x)| ≤ m)
    (hu : |(K *ᵥ (u - g.P φ K *ᵥ v)) x| ≤ e)
    (hQ : |g.Q φ (g.index x) x| ≤ q) :
    |(K *ᵥ u) x| ≤ q*(m+d)+e := by
  classical
  let Δ := J - (1-g.Q φ*g.P φ K)
  let p := g.P φ K *ᵥ v
  have hΔ (y : g.Y) : (∑ z, |Δ y z|) ≤ d := by
    refine (Finset.sum_congr rfl fun z _ => ?_).le.trans (hJ y)
    congr 1
    simp only [Δ, Matrix.sub_apply, Matrix.one_apply]
    ring
  have hcoarse : |((1-g.Q φ*g.P φ K) *ᵥ v) (g.index x)| ≤ m+d := by
    have hid : ((1-g.Q φ*g.P φ K) *ᵥ v) = J *ᵥ v - Δ *ᵥ v := by
      rw [← Matrix.sub_mulVec, show J - Δ = 1-g.Q φ*g.P φ K by
        dsimp [Δ]; abel]
    rw [hid, Pi.sub_apply]
    have h := mulVec_row_bound Δ v hv (g.index x)
    rw [mul_one] at h
    exact (abs_sub _ _).trans (add_le_add hm (h.trans (hΔ _)))
  have hp : |(K *ᵥ p) x| ≤ q*(m+d) := by
    dsimp only [p]
    rw [Matrix.mulVec_mulVec, normal_residual φ K hP, ← Matrix.mulVec_mulVec, Q_transpose_eval,
      abs_mul]
    exact mul_le_mul hQ hcoarse (abs_nonneg _) ((abs_nonneg _).trans hQ)
  have heq : K *ᵥ u = K *ᵥ p + K *ᵥ (u-p) := by
    rw [Matrix.mulVec_sub]
    abel
  rw [heq, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add hp hu)

/-- The residual estimate with global suprema on the prediction error and the coarse residual. -/
theorem residual_step {g : Grid} (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) (J : Matrix g.Y g.Y ℝ) (u : g.X → ℝ) (v : g.Y → ℝ)
    {m q d e : ℝ}
    (hP : g.A φ K * g.P φ K = (g.Q φ).transpose)
    (hJ : ∀ y, ∑ z, |J y z - (if y = z then 1 else 0) +
      (g.Q φ*g.P φ K) y z| ≤ d)
    (hm : ∀ y, |(J *ᵥ v) y| ≤ m) (hv : ∀ y, |v y| ≤ 1)
    (hu : ∀ x, |u x - (g.P φ K *ᵥ v) x| ≤ e)
    (hQ : ∀ x, |g.Q φ (g.index x) x| ≤ q) (x : g.X) :
    |(K *ᵥ u) x| ≤ q*(m+d)+(∑ y, |K x y|)*e :=
  residual_step_local φ K J u v hP hJ hv x (hm _)
    (mulVec_row_bound K _ hu x) (hQ x)

/-- A contraction by half the target ratio absorbs a geometrically decreasing forcing term. -/
theorem residual_budget_step {p A B M a : ℝ} (hp : 0 ≤ p)
    (hA : A ≤ p/2) (hB : B ≤ M*p/2) (j : ℕ)
    (ha₀ : 0 ≤ a) (ha : a ≤ M*p^j) :
    A*a + B*p^j ≤ M*p^(j+1) := by
  have h1 := mul_le_mul hA ha ha₀ (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hB (show 0 ≤ p^j by positivity)
  rw [pow_succ]
  nlinarith

end SigmaModel.DelRefinementEstimates

