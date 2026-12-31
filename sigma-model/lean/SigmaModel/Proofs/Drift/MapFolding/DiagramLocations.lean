module

public import SigmaModel.Proofs.Drift.MapFolding.RootedDiagram
public import SigmaModel.Proofs.Drift.MapFolding.BlockDisplacements

/-!
# From vertex slots to the displacements of L2435

The two vertices have independent positions. A covariance between slots
is oriented from the first vertex to the second whenever it joins them.
Each outer direction selects one prediction or coarse point-mass edge.
-/

public section

namespace SigmaModel.DriftMapFold

/-- A slot location relative to either of the two action centers. -/
structure SlotLocation (G : Type) where
  offset : G
  second : Bool

namespace SlotLocation

variable {G : Type} [AddCommGroup G]

@[expose] def atPosition (d : SlotLocation G) (a t : G) : G :=
  a + (if d.second then t else 0) + d.offset

theorem position_sub (u v : SlotLocation G) (h : u.second = true → v.second = true)
    (a t : G) :
    v.atPosition a t - u.atPosition a t =
      v.offset - u.offset + if !u.second && v.second then t else 0 := by
  have hb : (if v.second then t else 0) - (if u.second then t else 0) =
      if !u.second && v.second then t else 0 := by
    cases hu : u.second <;> cases hv : v.second
    · simp
    · simp
    · exact Bool.noConfusion (hv.symm.trans (h hu))
    · simp
  rw [atPosition, atPosition, ← hb]
  abel

end SlotLocation

/-- The edge offsets induced by selected covariances and selected mean slots. -/
@[expose] def slotDiagramOffsets {J E G : Type} [AddCommGroup G]
    (u v : J → SlotLocation G) (e : E → SlotLocation G) :
    DiagramOffsets J E G where
  noise j := (v j).offset - (u j).offset
  outer i := (e i).offset
  crosses j := !(u j).second && (v j).second
  second i := (e i).second

theorem slotDiagramOffsets_displacements {J E G : Type} [AddCommGroup G]
    (u v : J → SlotLocation G) (e : E → SlotLocation G)
    (h : ∀ j, (u j).second = true → (v j).second = true)
    (a t : G) (I : E → G) :
    (slotDiagramOffsets u v e).displacements a t I =
      (fun j => (v j).atPosition a t - (u j).atPosition a t,
        fun i => I i - (e i).atPosition a t) := by
  apply Prod.ext
  · funext j
    exact (SlotLocation.position_sub _ _ (h j) a t).symm
  · rfl

theorem slotDiagramOffsets_project {J E X : Type} [AddCommGroup X] (P : Periods X)
    (u v : J → SlotLocation Lattice) (e : E → SlotLocation Lattice)
    (h : ∀ j, (u j).second = true → (v j).second = true)
    (a t : X) (I : E → X) :
    ((slotDiagramOffsets u v e).map P.proj).displacements a t I =
      (fun j => (SlotLocation.atPosition ⟨P.proj (v j).offset, (v j).second⟩ a t -
        SlotLocation.atPosition ⟨P.proj (u j).offset, (u j).second⟩ a t),
        fun i => I i - SlotLocation.atPosition ⟨P.proj (e i).offset, (e i).second⟩ a t) := by
  have hs : (slotDiagramOffsets u v e).map P.proj =
      slotDiagramOffsets (fun j => ⟨P.proj (u j).offset, (u j).second⟩)
        (fun j => ⟨P.proj (v j).offset, (v j).second⟩)
        (fun i => ⟨P.proj (e i).offset, (e i).second⟩) := by
    unfold slotDiagramOffsets DiagramOffsets.map
    simp only [map_sub]
  rw [hs]
  exact slotDiagramOffsets_displacements
    (fun j => ⟨P.proj (u j).offset, (u j).second⟩)
    (fun j => ⟨P.proj (v j).offset, (v j).second⟩)
    (fun i => ⟨P.proj (e i).offset, (e i).second⟩) h a t I

end SigmaModel.DriftMapFold

