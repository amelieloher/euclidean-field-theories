module

public import Phi44.Proofs.S7b.Fresh.Kernel
import Mathlib.Tactic.Linarith

/-!
# Moving exponential envelopes along a connection

The triangle inequality transfers one exponential to the next centre.
When one rate is strictly faster the difference is available for a
uniform row sum.
-/

open Finset

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
public theorem kernel_anti {r s : ℝ} (h : r ≤ s) (x y : TorusSite N) :
    kernel s x y ≤ kernel r x y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (coercive_dist_nonneg _ _))

/-- Moving a kernel centre costs a positive exponential of the distance moved. -/
public theorem kernel_move {r : ℝ} (hr : 0 ≤ r) (x u y : TorusSite N) :
    kernel r x y ≤ Real.exp (r * torusDist x u) * kernel r u y := by
  unfold kernel
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (coercive_dist_triangle u x y) hr
  rw [coercive_dist_comm u x] at h
  linarith only [h]

omit [NeZero N] in
/-- Pull a positive exponential into a decaying kernel. -/
public theorem kernel_mul_growth (r s : ℝ) (x y : TorusSite N) :
    kernel r x y * Real.exp (s * torusDist x y) = kernel (r - s) x y := by
  unfold kernel
  rw [← Real.exp_add]
  congr 1
  ring

/-- Combining a fast kernel with a slow kernel preserves the slow rate. -/
public theorem kernel_convolve {r s : ℝ} (hs : 0 ≤ s) (hrs : s < r) (x y : TorusSite N) :
    ∑ u, kernel r x u * kernel s u y ≤ coerciveExpMass (r - s) * kernel s x y := by
  have h (u : TorusSite N) := kernel_move hs u x y
  calc
    _ ≤ ∑ u, kernel (r - s) x u * kernel s x y := by
      refine sum_le_sum fun u _ => ?_
      apply (mul_le_mul_of_nonneg_left (h u) (kernel_nonneg _ _ _)).trans_eq
      rw [← mul_assoc, coercive_dist_comm u x, kernel_mul_growth]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (kernel_row (sub_pos.mpr hrs) x) (kernel_nonneg _ _ _)

/-- The product of two kernels centred at the same endpoint, keeping
one kernel in the distance between the other endpoints. -/
public theorem kernel_split {r : ℝ} (hr : 0 ≤ r) (x h y : TorusSite N) :
    kernel (r + r) x y * kernel (r + r) h y ≤ kernel r x h * kernel r h y := by
  unfold kernel
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have htri := mul_le_mul_of_nonneg_left (coercive_dist_triangle x y h) hr
  rw [coercive_dist_comm y h] at htri
  linarith only [htri, mul_nonneg hr (coercive_dist_nonneg x y)]

end Phi44.Proofs.Fresh
