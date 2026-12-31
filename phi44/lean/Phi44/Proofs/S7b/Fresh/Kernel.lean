module

public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith

/-!
# Exponential kernels for the fresh difference

The two-index inverse in (e.inverse) couples the differentiated column to a
three-index envelope. Paper lines 1588–1591 use half the decay for the two
output sites and half to sum the integration sites.
-/

open Finset

namespace Phi44.Proofs.Fresh

/-- An exponential of the torus distance. -/
@[expose] public noncomputable def kernel {N : ℕ} (a : ℝ) (x y : TorusSite N) : ℝ :=
  Real.exp (-a * torusDist x y)

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
public theorem kernel_nonneg (a : ℝ) (x y : TorusSite N) : 0 ≤ kernel a x y :=
  Real.exp_nonneg _

omit [NeZero N] in
public theorem kernel_comm (a : ℝ) (x y : TorusSite N) : kernel a x y = kernel a y x := by
  rw [kernel, kernel, coercive_dist_comm x y]

public theorem kernel_row {a : ℝ} (ha : 0 < a) (x : TorusSite N) :
    ∑ y, kernel a x y ≤ coerciveExpMass a :=
  coercive_sum_exp a ha x

/-- The derivative kernel, rooted at the coarse centre. -/
public theorem fieldDerivative_kernel {a r : ℝ} (ha : 0 < a) (hr : 2 * a ≤ r)
    (x u p : TorusSite N) :
    ∑ i, ∑ j, Real.exp (-a * (torusDist x i + torusDist u j)) *
      ∑ z, kernel a z p *
        ∑ w, Real.exp (-r * (torusDist w i + torusDist w j + torusDist w z))
      ≤ coerciveExpMass (a / 2) ^ 4 * (kernel (a / 2) x p * kernel (a / 2) u p) := by
  let R := coerciveExpMass (a / 2)
  let K := kernel (N := N) (a / 2)
  let E := K x p * K u p
  have ha' : 0 < a / 2 := by positivity
  have hR : 0 ≤ R := (coerciveExpMass_pos ha').le
  have hK (v w : TorusSite N) : 0 ≤ K v w := kernel_nonneg _ _ _
  have hE : 0 ≤ E := mul_nonneg (hK _ _) (hK _ _)
  have hk (i j z w : TorusSite N) :
      Real.exp (-a * (torusDist x i + torusDist u j)) * (kernel a z p *
        Real.exp (-r * (torusDist w i + torusDist w j + torusDist w z))) ≤
        E * (K x i * K i w * K w z * K w j) := by
    have d1 := coercive_dist_triangle x i p
    have d2 := coercive_dist_triangle i w p
    have d3 := coercive_dist_triangle u j p
    have d4 := coercive_dist_triangle j w p
    have d5 := coercive_dist_triangle w z p
    rw [coercive_dist_comm i w] at d2
    rw [coercive_dist_comm j w] at d4
    have hd :
        torusDist x p + torusDist u p + (torusDist x i + torusDist w i + torusDist w z + torusDist w j) ≤
          2 * (torusDist x i + torusDist u j + torusDist z p +
            2 * (torusDist w i + torusDist w j + torusDist w z)) := by
      linarith only [d1, d2, d3, d4, d5, coercive_dist_nonneg u j, coercive_dist_nonneg w z,
        coercive_dist_nonneg w i, coercive_dist_nonneg w j]
    dsimp [E, K, kernel]
    rw [coercive_dist_comm i w]
    simp only [← Real.exp_add, Real.exp_le_exp]
    have hsum : 0 ≤ torusDist w i + torusDist w j + torusDist w z :=
      add_nonneg (add_nonneg (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _))
        (coercive_dist_nonneg _ _)
    linarith only [mul_le_mul_of_nonneg_left hd ha'.le, mul_le_mul_of_nonneg_right hr hsum]
  have hrow (v : TorusSite N) : ∑ w, K v w ≤ R := kernel_row ha' v
  calc
    _ = ∑ i, ∑ j, ∑ z, ∑ w, Real.exp (-a * (torusDist x i + torusDist u j)) *
          (kernel a z p * Real.exp (-r * (torusDist w i + torusDist w j + torusDist w z))) := by
      simp only [mul_sum]
    _ ≤ ∑ i, ∑ j, ∑ z, ∑ w, E * (K x i * K i w * K w z * K w j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun z _ => sum_le_sum fun w _ => hk i j z w
    _ = E * (∑ i, K x i * ∑ w, K i w * ((∑ z, K w z) * ∑ j, K w j)) := by
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ z, ∑ w, ∑ j, E * (K x i * K i w * K w z * K w j) := by
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_comm
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring
    _ ≤ E * (R * (R * (R * R))) := by
      apply mul_le_mul_of_nonneg_left _ hE
      calc
        _ ≤ ∑ i, K x i * (R * (R * R)) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hK _ _)
          calc
            _ ≤ ∑ w, K i w * (R * R) := by
              refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
                (mul_le_mul (hrow w) (hrow w) (sum_nonneg fun z _ => hK _ _) hR) (hK _ _)
            _ ≤ _ := by
              rw [← sum_mul]
              exact mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg hR hR)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hrow x) (mul_nonneg hR (mul_nonneg hR hR))
    _ = _ := by unfold E R; ring

end Phi44.Proofs.Fresh
