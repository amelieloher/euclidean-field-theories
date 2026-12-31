module

public import SigmaModel.Defs.Exp.Selections

/-! Finite support and tuple reindexing for the output symmetry at L1752. -/

public section

namespace SigmaModel.OutputSymmetryTools

open Bg.Polymer
open Classical

variable {A B I : Type}

theorem map_biUnion_of {f : A → Finset B} {g : I → Finset B}
    (e : A ≃ I) (v : B ≃ B) (C : Finset A)
    (h : ∀ x ∈ C, g (e x) = (f x).map v.toEmbedding) :
    (C.map e.toEmbedding).biUnion g = (C.biUnion f).map v.toEmbedding := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_map_equiv]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨e.symm x, hx, ?_⟩
    have he := h (e.symm x) hx
    rw [e.apply_symm_apply] at he
    simpa only [he, Finset.mem_map_equiv] using hy
  · rintro ⟨x, hx, hy⟩
    refine ⟨e x, by simpa using hx, ?_⟩
    simpa only [h x hx, Finset.mem_map_equiv] using hy

theorem connected_map_of {f : A → Finset B} {g : I → Finset B}
    (e : A ≃ I) (v : B ≃ B) (C : Finset A)
    (h : ∀ x ∈ C, g (e x) = (f x).map v.toEmbedding) :
    connected g (C.map e.toEmbedding) ↔ connected f C := by
  let ev : (C : Set A) ≃ (C.map e.toEmbedding : Set I) :=
    e.subtypeEquiv (fun x => by simp)
  let iso : (overlapGraph f).induce (C : Set A) ≃g
      (overlapGraph g).induce (C.map e.toEmbedding : Set I) :=
    { toEquiv := ev
      map_rel_iff' := by
        intro x y
        change (overlapGraph g).Adj (e x.val) (e y.val) ↔
          (overlapGraph f).Adj x.val y.val
        simp only [overlapGraph, SimpleGraph.fromRel_adj, h x.val x.property,
          h y.val y.property, Finset.disjoint_map, ne_eq, e.apply_eq_iff_eq] }
  exact iso.connected_iff.symm

theorem pairwiseDisjoint_map_of {f : A → Finset B} {g : I → Finset B}
    (e : A ≃ I) (v : B ≃ B) (C : Finset A)
    (h : ∀ x ∈ C, g (e x) = (f x).map v.toEmbedding) :
    pairwiseDisjoint g (C.map e.toEmbedding) ↔ pairwiseDisjoint f C := by
  simp only [pairwiseDisjoint, Finset.mem_map_equiv]
  constructor
  · intro hd x hx y hy hne
    simpa [h x hx, h y hy, Finset.disjoint_map] using
      hd (e x) (by simpa using hx) (e y) (by simpa using hy) (e.injective.ne hne)
  · intro hd x hx y hy hne
    have hh := hd (e.symm x) hx (e.symm y) hy (e.symm.injective.ne hne)
    have hx' := h (e.symm x) hx
    have hy' := h (e.symm y) hy
    rw [e.apply_symm_apply] at hx' hy'
    rwa [hx', hy', Finset.disjoint_map]

theorem tupleGraph_map_of (f : A → Finset B) (g : I → Finset B)
    (e : A ≃ I) (v : B ≃ B) (c : Tuple A)
    (h : ∀ i, g (e (c.2 i)) = (f (c.2 i)).map v.toEmbedding) :
    tupleGraph g ⟨c.1, e ∘ c.2⟩ = tupleGraph f c := by
  ext i j
  simp [tupleGraph, overlapGraph, SimpleGraph.fromRel_adj, h, Finset.disjoint_map]

theorem map_toLeft_sum {A' B' : Type} (e : A ≃ A') (v : B ≃ B')
    (D : Finset (A ⊕ B)) :
    (D.map (e.sumCongr v).toEmbedding).toLeft = D.toLeft.map e.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem map_toRight_sum {A' B' : Type} (e : A ≃ A') (v : B ≃ B')
    (D : Finset (A ⊕ B)) :
    (D.map (e.sumCongr v).toEmbedding).toRight = D.toRight.map v.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

end SigmaModel.OutputSymmetryTools
