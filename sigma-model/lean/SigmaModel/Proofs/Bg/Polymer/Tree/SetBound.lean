module

public import SigmaModel.Proofs.Bg.Polymer.Tree.RootedBound

/-! The constant-one bound for finite sets in `TreeJoining` (L1703–1710, L2924–2930). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg.Polymer.Joining

open Finset SimpleGraph TreeEdges

/-- All spanning edge sets which are trees. -/
@[expose] def treeEdges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun E => (graph E).IsTree)

theorem treeEdges_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (treeEdges G).card = spanningTreeCount G := rfl

theorem mem_treeEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)} :
    E ∈ treeEdges G ↔ E ⊆ G.edgeFinset ∧ (graph E).IsTree := by
  simp [treeEdges]

theorem graph_le_of_mem_treeEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (h : E ∈ treeEdges G) : graph E ≤ G := by
  intro x y hxy
  exact mem_edgeFinset.mp ((mem_treeEdges.mp h).1
    ((graph_adj (mem_treeEdges.mp h).1).mp hxy))

/-- A graph isomorphism preserves the number of spanning trees. -/
theorem spanningTreeCount_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    spanningTreeCount G = spanningTreeCount H := by
  let f := e.toEquiv.toEmbedding.sym2Map
  have hmap : G.edgeFinset.map f = H.edgeFinset := by
    ext d
    induction d using Sym2.ind with
    | _ x y =>
      have hd : f s(e.symm x, e.symm y) = s(x, y) := by simp [f]
      rw [← hd, mem_map', hd, mem_edgeFinset, mem_edgeFinset]
      exact e.symm.map_rel_iff
  have ht {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) :
      (graph E).IsTree ↔ (graph (E.map f)).IsTree := by
    have hm : E.map f ⊆ H.edgeFinset := hmap ▸ map_subset_map.mpr hE
    let e' : graph E ≃g graph (E.map f) :=
      ⟨e.toEquiv, fun {x y} => by
        rw [graph_adj hE, graph_adj hm]
        change f s(x, y) ∈ E.map f ↔ s(x, y) ∈ E
        exact mem_map' f⟩
    exact e'.isTree_iff
  rw [← treeEdges_card, ← treeEdges_card]
  refine card_bij (fun E _ => E.map f) ?_ ?_ ?_
  · intro E hE
    have ⟨hE, hEt⟩ := mem_treeEdges.mp hE
    exact mem_treeEdges.mpr ⟨hmap ▸ map_subset_map.mpr hE, (ht hE).mp hEt⟩
  · intro E _ F _ h
    exact map_injective f h
  · intro E hE
    have ⟨hE, hEt⟩ := mem_treeEdges.mp hE
    obtain ⟨F, hF, rfl⟩ := subset_map_iff.mp (hmap.symm ▸ hE)
    exact ⟨F, mem_treeEdges.mpr ⟨hF, (ht hF).mpr hEt⟩, rfl⟩

/-- Weight of a focused finite set with its allowed spanning trees. -/
@[expose] def setWeight {P : Type*} (G : SimpleGraph P) (κ : P → ℝ)
    (focus : P → Prop) (D : Finset P) : ℝ :=
  if ∃ p ∈ D, focus p then
    (spanningTreeCount (G.induce (D : Set P)) : ℝ) * ∏ p ∈ D, κ p
  else 0

theorem setWeight_nonneg {P : Type*} (G : SimpleGraph P) {κ : P → ℝ}
    (hκ : ∀ p, 0 ≤ κ p) (focus : P → Prop) (D : Finset P) :
    0 ≤ setWeight G κ focus D := by
  unfold setWeight
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun _ _ => hκ _))
  · rfl

theorem set_sum_bound {P : Type*} {G : SimpleGraph P} {κ a : P → ℝ}
    (hκ : ∀ p, 0 ≤ κ p) (hKP : FiniteTest G κ a) (focus : P → Prop) (C : ℝ)
    (hC : ∀ S : Finset P, ∑ p ∈ S, (if focus p then κ p * Real.exp (a p) else 0) ≤ C)
    (S : Finset (Finset P)) : ∑ D ∈ S, setWeight G κ focus D ≤ C := by
  let T := S.filter (fun D => ∃ p ∈ D, focus p)
  have hits (D : T) : ∃ p ∈ D.val, focus p := (mem_filter.mp D.property).2
  let I := Σ D : T, ↥(treeEdges (G.induce (D.val : Set P)))
  let ψ (i : I) : Rooted G :=
    Rooted.ofInduce i.1.val ⟨(hits i.1).choose, (hits i.1).choose_spec.1⟩
      (graph i.2.val) (graph_le_of_mem_treeEdges i.2.property)
      (mem_treeEdges.mp i.2.property).2
  have hψ (i : I) :
      (ψ i).root = (hits i.1).choose ∧ (ψ i).verts = i.1.val ∧
        (ψ i).graph = (graph i.2.val).spanningCoe :=
    Rooted.ofInduce_data _ _ _ _ _
  have hi : Function.Injective ψ := by
    rintro ⟨D, E⟩ ⟨D', E'⟩ h
    have hD : D = D' := Subtype.ext ((hψ ⟨D, E⟩).2.1.symm.trans
      ((congrArg Rooted.verts h).trans (hψ ⟨D', E'⟩).2.1))
    subst D'
    have hg : (graph E.val).spanningCoe = (graph E'.val).spanningCoe :=
      (hψ ⟨D, E⟩).2.2.symm.trans ((congrArg Rooted.graph h).trans (hψ ⟨D, E'⟩).2.2)
    have hg' : graph E.val = graph E'.val := by
      simpa only [induce_spanningCoe] using
        congrArg (fun H : SimpleGraph P => H.induce (D.val : Set P)) hg
    have he : E = E' := Subtype.ext <|
      (edgeFinset_graph (mem_treeEdges.mp E.property).1).symm.trans
        ((congrArg (fun H => H.edgeFinset) hg').trans
          (edgeFinset_graph (mem_treeEdges.mp E'.property).1))
    subst E'
    rfl
  let U : Finset (Rooted G) := (univ : Finset I).image ψ
  have hsum : (∑ t ∈ U, t.weight κ) = ∑ D ∈ S, setWeight G κ focus D := by
    rw [sum_image (fun _ _ _ _ h => hi h), Fintype.sum_sigma]
    simp_rw [Rooted.weight, fun D E => (hψ ⟨D, E⟩).2.1]
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, treeEdges_card]
    rw [Finset.univ_eq_attach, Finset.sum_attach T (fun D =>
      (spanningTreeCount (G.induce (D : Set P)) : ℝ) * ∏ p ∈ D, κ p)]
    unfold setWeight
    exact Finset.sum_filter _ _
  rw [← hsum]
  refine (rooted_focus_bound hκ hKP focus U (fun t ht => ?_)).trans (hC _)
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  rw [(hψ i).1]
  exact (hits i.1).choose_spec.2

end SigmaModel.Bg.Polymer.Joining
