module

public import SigmaModel.Proofs.Drift.MapRegularity.DiagramFamily

/-!
# Reindexing diagram shapes for `DriftMapRegularity`

L2343–2346. A finite type of edge occurrences and a finite type of position
slots can be used with the common graph estimate.
-/

@[expose] public section

namespace SigmaModel.DriftMapRegularity

noncomputable section

def DiagramShape.ofFinite {U E : Type} [Fintype U] [Fintype E] {m : ℕ}
    (src dst : E → U ⊕ Fin m) (h : DiagramConnected src dst) : DiagramShape m := by
  let e := Fintype.equivFin E
  let v := (Fintype.equivFin U).sumCongr (Equiv.refl (Fin m))
  exact ⟨Fintype.card U, Fintype.card E, v ∘ src ∘ e.symm, v ∘ dst ∘ e.symm, by
    intro p q
    have hp : Relation.ReflTransGen (DiagramAdj (v ∘ src ∘ e.symm) (v ∘ dst ∘ e.symm))
        (v (v.symm p)) (v (v.symm q)) :=
      (h (v.symm p) (v.symm q)).lift v (fun a b he => by
        obtain ⟨i, hi⟩ := he
        refine ⟨e i, ?_⟩
        rcases hi with hi | hi
        · exact Or.inl ⟨by simp [hi.1], by simp [hi.2]⟩
        · exact Or.inr ⟨by simp [hi.1], by simp [hi.2]⟩)
    simpa only [Equiv.apply_symm_apply] using hp⟩

def reindexEdges {U E X : Type} [Fintype U] [Fintype E] {m : ℕ}
    (K : E → ℝ → (U ⊕ Fin m → X) → ℝ)
    (e : Fin (Fintype.card E)) (u : ℝ) (x : Fin (Fintype.card U) ⊕ Fin m → X) : ℝ :=
  K ((Fintype.equivFin E).symm e) u
    (x ∘ (Fintype.equivFin U).sumCongr (Equiv.refl (Fin m)))

theorem reindex_sumValue {U E X : Type} [Fintype U] [DecidableEq U]
    [Fintype E] [Fintype X] {m : ℕ}
    (src dst : E → U ⊕ Fin m) (h : DiagramConnected src dst) (I : Fin m → X)
    (K : E → ℝ → (U ⊕ Fin m → X) → ℝ) (u : ℝ) :
    (DiagramShape.ofFinite src dst h).sumValue I (reindexEdges K) u =
      ∑ z : U → X, ∏ e, K e u (Sum.elim z I) := by
  let q := (Fintype.equivFin U).arrowCongr (Equiv.refl X)
  change (∑ z : Fin (Fintype.card U) → X,
    ∏ e : Fin (Fintype.card E), reindexEdges K e u (Sum.elim z I)) = _
  rw [← q.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  unfold reindexEdges
  let v := (Fintype.equivFin U).sumCongr (Equiv.refl (Fin m))
  let g (e : E) := K e u (Sum.elim (q z) I ∘ v)
  change (∏ e, g ((Fintype.equivFin E).symm e)) = _
  rw [(Fintype.equivFin E).symm.prod_comp g]
  have he : Sum.elim (q z) I ∘ v = Sum.elim z I := by
    funext x
    cases x <;> simp [q, v]
  simp only [g, he]

end

end SigmaModel.DriftMapRegularity
