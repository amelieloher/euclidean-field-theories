module

public import SigmaModel.Statements.Obs.Loads

/-!
# JoinedSupport (L1096, L1471, L2070)

Paths in overlapping connected supports join through a common site.

-/

public section

open scoped Classical

namespace SigmaModel

open Bg.Polymer

private theorem union_connected {ι B : Type*} (G : SimpleGraph B) (I : SimpleGraph ι)
    (S : ι → Set B) (U : Set B)
    (hU : ∀ b, b ∈ U ↔ ∃ i, b ∈ S i) (hS : ∀ i, (G.induce (S i)).Connected)
    (hI : I.Connected)
    (hadj : ∀ i j, I.Adj i j → (S i ∩ S j).Nonempty) : (G.induce U).Connected := by
  obtain ⟨i₀⟩ := hI.nonempty
  obtain ⟨⟨u, hu⟩⟩ := (hS i₀).nonempty
  have hsub : ∀ i, S i ⊆ U := fun i b hb => (hU b).mpr ⟨i, hb⟩
  have step : ∀ i x y (hx : x ∈ S i) (hy : y ∈ S i),
      (G.induce U).Reachable ⟨x, hsub i hx⟩ ⟨y, hsub i hy⟩ := fun i x y hx hy =>
    ((hS i).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (SimpleGraph.induceHomOfLE G (hsub i)).toHom
  have key : ∀ i, Relation.ReflTransGen I.Adj i₀ i → ∀ v (hv : v ∈ S i),
      (G.induce U).Reachable ⟨u, hsub i₀ hu⟩ ⟨v, hsub i hv⟩ := by
    intro i hi
    induction hi with
    | refl => exact fun v hv => step i₀ u v hu hv
    | tail _ h ih =>
      intro v hv
      obtain ⟨w, hw1, hw2⟩ := hadj _ _ h
      exact (ih w hw1).trans (step _ w v hw2 hv)
  have : Nonempty U := ⟨⟨u, hsub i₀ hu⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨i, hi⟩ := (hU x).mp x.2
  obtain ⟨j, hj⟩ := (hU y).mp y.2
  have reach k := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hI.preconnected i₀ k)
  exact (key i (reach i) x hi).symm.trans (key j (reach j) y hj)

private theorem overlap {Q B : Type*} (s : Q → Finset B) (x y : Q) (h : (overlapGraph s).Adj x y) :
    ((s x : Set B) ∩ s y).Nonempty := by
  rw [overlapGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · obtain ⟨b, h1, h2⟩ := Finset.not_disjoint_iff.mp h; exact ⟨b, h1, h2⟩
  · obtain ⟨b, h1, h2⟩ := Finset.not_disjoint_iff.mp h; exact ⟨b, h2, h1⟩

theorem JoinedSupport.proof : JoinedSupport.Stmt := by
  intro P B G supp hs
  refine ⟨fun D hD => ?_, fun c hc => ?_⟩
  · exact union_connected G _ (fun p : (D : Set P) => (supp p : Set B)) _
      (fun b => by simp [supportUnion]) (fun p => hs p) hD (fun x y h => overlap supp x y h)
  · exact union_connected G _ (fun i => (supp (c.2 i) : Set B)) _
      (fun b => by simp [tupleSupport]) (fun p => hs _) hc (fun x y h => overlap (supp ∘ c.2) x y h)

end SigmaModel
