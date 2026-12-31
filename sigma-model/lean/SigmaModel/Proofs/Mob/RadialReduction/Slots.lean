module

public import SigmaModel.Proofs.Mob.RadialReduction.TensorProduct
public import Mathlib.Data.Fintype.EquivFin

/-!
# Tensor slots in a merged group
L5194. The original slot labels determine the order of the concatenation,
even when the groups are nonconsecutive in the initial tensor.
-/

public section

namespace SigmaModel.MobRadialReduction

noncomputable section

variable {I : Type} [DecidableEq I]

/-- Enumerate the slots of one group. -/
def slotEnum (C : Finset I) : Fin C.card ≃ C :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm

/-- Split the slots of the union of two disjoint groups. -/
def unionSplit (C D : Finset I) (h : Disjoint C D) : (C ∪ D : Finset I) ≃ C ⊕ D where
  toFun x := if hx : x.1 ∈ C then Sum.inl ⟨x.1,hx⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  invFun x := Sum.elim
    (fun c : C => ⟨c.1,Finset.mem_union_left _ c.2⟩)
    (fun d : D => ⟨d.1,Finset.mem_union_right _ d.2⟩) x
  left_inv x := by
    dsimp
    split <;> rfl
  right_inv x := by
    cases x with
    | inl c => simp [c.2]
    | inr d =>
      have hn : d.1 ∉ C := fun hc => (Finset.disjoint_left.mp h) hc d.2
      simp [hn]

/-- The splitting used to concatenate the two tensors in the original slot order. -/
def slotSplit (C D : Finset I) (h : Disjoint C D) :
    Fin (C ∪ D).card ≃ Fin C.card ⊕ Fin D.card :=
  (slotEnum (C ∪ D)).trans ((unionSplit C D h).trans
    (Equiv.sumCongr (slotEnum C).symm (slotEnum D).symm))

theorem slotSplit_left (C D : Finset I) (h : Disjoint C D) (i : Fin C.card) :
    (slotEnum (C ∪ D) ((slotSplit C D h).symm (.inl i))).1 = (slotEnum C i).1 := by
  simp [slotSplit, unionSplit]

theorem slotSplit_right (C D : Finset I) (h : Disjoint C D) (i : Fin D.card) :
    (slotEnum (C ∪ D) ((slotSplit C D h).symm (.inr i))).1 = (slotEnum D i).1 := by
  simp [slotSplit, unionSplit]

/-- A coordinate of the merged tensor is the product of the original coordinates
at the corresponding original slot labels. -/
theorem tensorJoin_slots {n : ℕ} (C D : Finset I) (h : Disjoint C D)
    (v : Tensor n C.card) (w : Tensor n D.card) (J : I → Fin n) :
    tensorJoin (slotSplit C D h) v w (fun i => J (slotEnum (C ∪ D) i).1) =
      v (fun i => J (slotEnum C i).1) * w (fun i => J (slotEnum D i).1) := by
  rw [tensorJoin_apply]
  simp [slotSplit_left, slotSplit_right]

end

end SigmaModel.MobRadialReduction
