module

public import SigmaModel.Defs.Drift.Map

/-! Labelled tensor periodization for `DriftPlaneMap` (L2275–2277, L2302). -/

public section

namespace SigmaModel.DriftPlaneMap

theorem fold_tensor_translate {d m : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {T : DriftTensor d Lattice (m + 1)}
    (hT : ∀ z I w, T (fun k => z + I k) w = T I w)
    (a : X) (I : Fin (m + 1) → X) (w : Fin (m + 1) → Amb d) :
    driftFoldTensor P T (fun k => a + I k) w = driftFoldTensor P T I w := by
  let b := P.lift (a + I 0) - P.lift (I 0)
  have hb : P.proj b = a := by simp [b, P.proj_lift]
  let e (i : Fin m) :
      {z : Lattice // P.proj z = I i.succ} ≃
        {z : Lattice // P.proj z = a + I i.succ} :=
    { toFun := fun z => ⟨b + z.val, by rw [map_add, hb, z.property]⟩
      invFun := fun z => ⟨z.val - b, by simp [map_sub, z.property, hb, add_comm a]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel _ _) }
  unfold driftFoldTensor
  rw [← (Equiv.piCongrRight e).tsum_eq]
  apply tsum_congr
  intro z
  let J : Fin (m + 1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  have hI :
      (Fin.cons (P.lift (a + I 0)) fun i => (e i (z i)).val) = fun i => b + J i := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [b, J]
  change T (Fin.cons (P.lift (a + I 0)) fun i => (e i (z i)).val) w = T J w
  rw [hI, hT]

theorem fold_tensor_isotropic {d m : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {T : DriftTensor d Lattice (m + 1)} (hT : IsDriftIsotropic T) :
    IsDriftIsotropic (driftFoldTensor P T) := by
  intro R I w
  unfold driftFoldTensor
  exact tsum_congr fun z => hT R _ w

end SigmaModel.DriftPlaneMap
