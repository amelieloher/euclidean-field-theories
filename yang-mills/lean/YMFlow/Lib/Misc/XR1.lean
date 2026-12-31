module

public import Mathlib.Data.ENNReal.Holder
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# YMFlow.Lib.Misc.XR1

Library subject `Misc`: declarations with the same type in several M4–M6 proofs, copied here
unchanged except for their namespace. Sources:

- `YMFlow.M456.Proofs.QuadTransfer` (`Lp.lean`: `holder663`; `Grad.lean`: `list_sum_sub`)
- `YMFlow.M456.Proofs.MovingMoments` (`Prob.lean`: `holder632`)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.Misc

instance holder663 : ENNReal.HolderTriple 6 6 3 := ⟨by
  rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

instance holder632 : ENNReal.HolderTriple 6 3 2 := by
  have h : NNReal.HolderTriple 6 3 2 :=
    ⟨by rw [← NNReal.coe_inj]; push_cast; norm_num, by norm_num, by norm_num⟩
  exact_mod_cast (ENNReal.holderTriple_coe_iff (by norm_num)).2 h

theorem list_sum_sub {β : Type} (l : List β) (f g : β → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun b => f b - g b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

end YMFlow.Lib.Misc
