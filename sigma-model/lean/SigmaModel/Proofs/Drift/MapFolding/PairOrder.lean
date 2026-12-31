module

public import Mathlib.Order.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The order on two sets of vertex labels

L2435. Use the ordinary decidable equality of the disjoint sum, so
partitions and their subtypes are shared with the unordered slot labels.
-/

@[expose] public section

namespace SigmaModel.DriftMapFold

@[reducible] def pairLabelOrder (n l : ℕ) : LinearOrder (Fin n ⊕ Fin l) :=
  let e : Fin n ⊕ Fin l ≃ Fin (n + l) := finSumFinEquiv
  let o := LinearOrder.lift' e e.injective
  let dec : DecidableEq (Fin n ⊕ Fin l) := inferInstance
  { o with
    toDecidableEq := dec
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h : dec = o.toDecidableEq := Subsingleton.elim _ _
      rw [h]
      exact o.compare_eq_compareOfLessAndEq a b }

end SigmaModel.DriftMapFold
