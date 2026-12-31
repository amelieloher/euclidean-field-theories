module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Coercive.Geometry

/-! Exponential convolution for the transfer fluctuation bound (paper line 1594). -/

public section

open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The spatial kernel at one level in the transfer estimates. -/
@[expose] noncomputable def shiftKernel (r : ℝ) (x y : TorusSite N) : ℝ :=
  Real.exp (-r * torusDist x y)

omit [NeZero N] in
private theorem shiftKernel_nonneg (r : ℝ) (x y : TorusSite N) : 0 ≤ shiftKernel r x y :=
  Real.exp_nonneg _

omit [NeZero N] in
private theorem shiftKernel_add (r s : ℝ) (x y : TorusSite N) :
    shiftKernel (r + s) x y = shiftKernel r x y * shiftKernel s x y := by
  unfold shiftKernel
  rw [← Real.exp_add]
  congr 1
  ring

omit [NeZero N] in
private theorem shiftKernel_symm (r : ℝ) (x y : TorusSite N) :
    shiftKernel r x y = shiftKernel r y x := by rw [shiftKernel, shiftKernel, torusDist_comm]

private theorem shiftKernel_triangle {r : ℝ} (hr : 0 ≤ r) (x y z : TorusSite N) :
    shiftKernel r x y * shiftKernel r y z ≤ shiftKernel r x z := by
  unfold shiftKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (coercive_dist_triangle x y z) hr
  linarith only [h]

omit [NeZero N] in
private theorem shiftKernel_antitone {r s : ℝ} (h : r ≤ s) (x y : TorusSite N) :
    shiftKernel s x y ≤ shiftKernel r x y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (coercive_dist_nonneg _ _))

private theorem shiftKernel_convolution {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) (x a : TorusSite N) :
    (∑ i, shiftKernel (r + r) x i * shiftKernel s a i) ≤
      coerciveExpMass r * shiftKernel r x a := by
  calc
    _ ≤ ∑ i, shiftKernel r x i * shiftKernel r x a := by
      apply sum_le_sum
      intro i _
      rw [shiftKernel_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (shiftKernel_nonneg _ _ _)
      calc
        _ ≤ shiftKernel r x i * shiftKernel r a i :=
          mul_le_mul_of_nonneg_left (shiftKernel_antitone hs _ _) (shiftKernel_nonneg _ _ _)
        _ ≤ _ := shiftKernel_symm r a i ▸ shiftKernel_triangle hr.le x i a
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp r hr x) (shiftKernel_nonneg _ _ _)

private theorem shiftKernel_two_ends {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y k : TorusSite N) :
    (∑ a, shiftKernel r x a * shiftKernel r y a * shiftKernel (r + r + s) a k) ≤
      coerciveExpMass s * (shiftKernel r x k * shiftKernel r y k) := by
  calc
    _ ≤ ∑ a, shiftKernel s a k * (shiftKernel r x k * shiftKernel r y k) := by
      apply sum_le_sum
      intro a _
      rw [shiftKernel_add, shiftKernel_add]
      calc
        _ = shiftKernel s a k * ((shiftKernel r x a * shiftKernel r a k) *
              (shiftKernel r y a * shiftKernel r a k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (shiftKernel_triangle hr.le x a k) (shiftKernel_triangle hr.le y a k)
            (mul_nonneg (shiftKernel_nonneg _ _ _) (shiftKernel_nonneg _ _ _))
            (shiftKernel_nonneg _ _ _)) (shiftKernel_nonneg _ _ _)
    _ ≤ _ := by
      rw [← sum_mul]
      simp_rw [shiftKernel_symm s _ k]
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp s hs k)
        (mul_nonneg (shiftKernel_nonneg _ _ _) (shiftKernel_nonneg _ _ _))

/-- The spatial sums from the inverse, the integrated third-derivative
envelope, and the deterministic column leave the two distances in line 1594. -/
theorem shift_fluctuation_convolution {r s : ℝ} (hr : 0 < r) (hs : r + r < s)
    (x y : TorusSite N) (g : TorusField N) (hg : ∀ k, 0 ≤ g k) :
    (∑ k, g k * ∑ a, shiftKernel s a k *
      (∑ i, shiftKernel (r + r) x i * shiftKernel s a i) *
      (∑ j, shiftKernel (r + r) y j * shiftKernel s a j)) ≤
      coerciveExpMass r ^ 2 * coerciveExpMass (s - (r + r)) *
        ∑ k, g k * (shiftKernel r x k * shiftKernel r y k) := by
  have hrs : r ≤ s := by linarith only [hr, hs]
  have hsp : 0 < s - (r + r) := sub_pos.mpr hs
  have hm : 0 ≤ coerciveExpMass r := (coerciveExpMass_pos hr).le
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  have hh (a : TorusSite N) :
      shiftKernel s a k * (∑ i, shiftKernel (r + r) x i * shiftKernel s a i) *
        (∑ j, shiftKernel (r + r) y j * shiftKernel s a j) ≤
      coerciveExpMass r ^ 2 * (shiftKernel r x a * shiftKernel r y a * shiftKernel s a k) := by
    calc
      _ ≤ shiftKernel s a k * (coerciveExpMass r * shiftKernel r x a) *
            (coerciveExpMass r * shiftKernel r y a) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (shiftKernel_convolution hr hrs x a) (shiftKernel_nonneg _ _ _)
        · exact shiftKernel_convolution hr hrs y a
        · exact sum_nonneg fun j _ => mul_nonneg (shiftKernel_nonneg _ _ _) (shiftKernel_nonneg _ _ _)
        · exact mul_nonneg (shiftKernel_nonneg _ _ _) (mul_nonneg hm (shiftKernel_nonneg _ _ _))
      _ = _ := by ring
  calc
    _ ≤ g k * ∑ a, coerciveExpMass r ^ 2 *
        (shiftKernel r x a * shiftKernel r y a * shiftKernel s a k) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hh a) (hg k)
    _ = (g k * coerciveExpMass r ^ 2) *
        ∑ a, shiftKernel r x a * shiftKernel r y a * shiftKernel s a k := by
      rw [← mul_sum, mul_assoc]
    _ ≤ (g k * coerciveExpMass r ^ 2) *
        (coerciveExpMass (s - (r + r)) * (shiftKernel r x k * shiftKernel r y k)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hg k) (sq_nonneg _))
      simpa only [add_sub_cancel] using shiftKernel_two_ends hr hsp x y k
    _ = _ := by ring

end Phi44.Proofs
