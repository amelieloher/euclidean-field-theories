module

public import SigmaModel.Statements.Bg.Polymer.TreeJoining

/-!
# Relabeling positions in the Mayer sums

Block weights in the grouping at L1712 are invariant under the ordering of their positions.
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Mayer

open Polymer Finset

/-- Relabeling the vertices of a finite graph preserves its signed connected sum. -/
theorem ursell_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : ursell G = ursell H := by
  let f := e.toEquiv.toEmbedding.sym2Map
  let g := e.symm.toEquiv.toEmbedding.sym2Map
  have hfg : ∀ x, g (f x) = x := by
    intro x
    induction x using Sym2.inductionOn with
    | _ v w => change s(e.symm (e v), e.symm (e w)) = s(v, w); simp
  have hgf : ∀ x, f (g x) = x := by
    intro x
    induction x using Sym2.inductionOn with
    | _ v w => change s(e (e.symm v), e (e.symm w)) = s(v, w); simp
  have hmem : ∀ x, f x ∈ H.edgeFinset ↔ x ∈ G.edgeFinset := by
    intro x
    induction x using Sym2.inductionOn with
    | _ v w =>
      change s(e v, e w) ∈ H.edgeFinset ↔ s(v, w) ∈ G.edgeFinset
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
        (e.map_rel_iff : H.Adj (e v) (e w) ↔ G.Adj v w)
  have hpush {E : Finset (Sym2 V)} (hc : ∀ x y, Relation.ReflTransGen
      (fun a b => s(a, b) ∈ E) x y) (x y : W) :
      Relation.ReflTransGen (fun a b => s(a, b) ∈ E.map f) x y := by
    have hl := Relation.ReflTransGen.lift e
      (r := fun a b => s(a, b) ∈ E) (p := fun a b => s(a, b) ∈ E.map f)
      (fun a b hab => mem_map.mpr ⟨s(a, b), hab, rfl⟩)
      _ _ (hc (e.symm x) (e.symm y))
    simpa [Function.onFun] using hl
  have hpull {E : Finset (Sym2 W)} (hc : ∀ x y, Relation.ReflTransGen
      (fun a b => s(a, b) ∈ E) x y) (x y : V) :
      Relation.ReflTransGen (fun a b => s(a, b) ∈ E.map g) x y := by
    have hl := Relation.ReflTransGen.lift e.symm
      (r := fun a b => s(a, b) ∈ E) (p := fun a b => s(a, b) ∈ E.map g)
      (fun a b hab => mem_map.mpr ⟨s(a, b), hab, rfl⟩)
      _ _ (hc (e x) (e y))
    simpa [Function.onFun] using hl
  unfold ursell
  refine sum_nbij' (fun E => E.map f) (fun E => E.map g) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_filter, mem_powerset] at hE ⊢
    refine ⟨?_, hpush hE.2⟩
    rintro _ he
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    exact (hmem x).mpr (hE.1 hx)
  · intro E hE
    rw [mem_filter, mem_powerset] at hE ⊢
    refine ⟨?_, hpull hE.2⟩
    rintro _ he
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    exact (hmem (g x)).mp (by simpa only [hgf] using hE.1 hx)
  · intro E _
    rw [map_map, show f.trans g = Function.Embedding.refl _ by exact DFunLike.ext _ _ hfg, map_refl]
  · intro E _
    rw [map_map, show g.trans f = Function.Embedding.refl _ by exact DFunLike.ext _ _ hgf, map_refl]
  · intro E _
    rw [card_map]

/-- The hard-core factor is one exactly when the incompatibility graph has no edge. -/
@[expose] noncomputable def hardCore {V : Type*} [Fintype V] (G : SimpleGraph V) : ℂ :=
  if G.edgeFinset.Nonempty then 0 else 1

/-- Relabeling vertices also preserves the hard-core factor. -/
theorem hardCore_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : hardCore G = hardCore H := by
  simp only [hardCore, ← card_pos, e.card_edgeFinset_eq]

end SigmaModel.Bg.Mayer
