module

public import SigmaModel.Statements.Pin.Growth
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring

/-! PinSignedSquare, L4637–L4641. Expand the real inner products and use the weight sum.
-/

public section

open scoped BigOperators

namespace SigmaModel

theorem PinSignedSquare.proof : PinSignedSquare.Stmt := by
  intro Y E _ _ _ p u hp
  have h1 : ‖∑ y, p y • u y‖ ^ 2 =
      ∑ y, ∑ z, p y * p z * inner ℝ (u y) (u z) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : ∑ y, ∑ z, p y * p z * ‖u y - u z‖ ^ 2 =
      2 * (∑ y, p y * ‖u y‖ ^ 2) -
        2 * ∑ y, ∑ z, p y * p z * inner ℝ (u y) (u z) := by
    have a1 : ∑ y, ∑ z, p y * p z * ‖u y‖ ^ 2 = ∑ y, p y * ‖u y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      calc ∑ z, p y * p z * ‖u y‖ ^ 2 = (∑ z, p z) * (p y * ‖u y‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
        _ = _ := by rw [hp, one_mul]
    have a2 : ∑ y, ∑ z, p y * p z * ‖u z‖ ^ 2 = ∑ y, p y * ‖u y‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Eq.trans ?_ a1
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    calc _ = ∑ y, ∑ z, (p y * p z * ‖u y‖ ^ 2 + p y * p z * ‖u z‖ ^ 2 -
          2 * (p y * p z * inner ℝ (u y) (u z))) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
            rw [norm_sub_sq_real]; ring
      _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, a1, a2, ← Finset.mul_sum]
            ring
  rw [h1, h2]; ring

end SigmaModel
