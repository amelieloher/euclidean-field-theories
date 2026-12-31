module

public import SigmaModel.Statements.Pin.Local
public import Mathlib.Tactic.Ring

/-! PinDoubleDifference, L4528–L4537. Cancel the three terms by the zero marginals.
-/

public section

open scoped BigOperators

namespace SigmaModel

theorem PinDoubleDifference.proof : PinDoubleDifference.Stmt := by
  intro G _ K T o h1 h2
  have e1 : ∑ y, ∑ z, K y z * T y o = 0 := by
    simp only [← Finset.sum_mul, h1, zero_mul, Finset.sum_const_zero]
  have e2 : ∑ y, ∑ z, K y z * T o z = 0 := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul, h2, zero_mul, Finset.sum_const_zero]
  have e3 : ∑ y, ∑ z, K y z * T o o = 0 := by
    simp only [← Finset.sum_mul, h1, zero_mul, Finset.sum_const_zero]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3]
  ring

end SigmaModel
