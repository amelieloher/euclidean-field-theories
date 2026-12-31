module

public import SigmaModel.Proofs.Loc.Partition.EdgeGrouping
public import SigmaModel.Proofs.Loc.Partition.EdgeBound

/-! The pointwise spanning-tree majorant for `LocCoverPartition` (L2910–L2912). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.LocPartitionProof

open Finset SimpleGraph Bg.Polymer Bg.Polymer.TreeEdges

variable {V : Type} [Fintype V]

private theorem map_edgeFinset (G : SimpleGraph V) (D : Finset V) :
    (G.induce (D : Set V)).edgeFinset.map
        (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map =
      within G.edgeFinset D := by
  let f := (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_within]
    constructor
    · intro he
      obtain ⟨d, hd, hde⟩ := mem_map.mp he
      induction d using Sym2.ind with
      | _ a b =>
        change s(a.val, b.val) = s(x, y) at hde
        have hab : G.Adj a.val b.val := mem_edgeFinset.mp hd
        rcases Sym2.eq_iff.mp hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨mem_edgeFinset.mpr hab, a.property, b.property⟩
        · exact ⟨mem_edgeFinset.mpr hab.symm, b.property, a.property⟩
    · rintro ⟨hxy, hx, hy⟩
      exact mem_map.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), mem_edgeFinset.mpr
        (G.mem_edgeFinset.mp hxy), rfl⟩

private theorem induced_graph_eq (G : SimpleGraph V) (D : Finset V)
    (E : Finset (Sym2 (D : Set V))) (hE : E ⊆ (G.induce (D : Set V)).edgeFinset) :
    graph E = (graph (E.map
      (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map)).induce (D : Set V) := by
  let f := (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map
  have hsub : E.map f ⊆ G.edgeFinset :=
    (map_subset_map.mpr hE).trans ((map_edgeFinset G D) ▸ within_subset _ _)
  ext a b
  change (graph E).Adj a b ↔ (graph (E.map f)).Adj a.val b.val
  rw [graph_adj hE, graph_adj hsub]
  exact (mem_map' f).symm

private theorem optional_card_map (G H : SimpleGraph V) (D : Finset V)
    (E : Finset (Sym2 (D : Set V))) (hE : E ⊆ (G.induce (D : Set V)).edgeFinset) :
    ((E.map (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map) \
      H.edgeFinset).card = (E \ (H.induce (D : Set V)).edgeFinset).card := by
  let f := (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map
  let B := H.induce (D : Set V)
  change (E.map f \ H.edgeFinset).card = (E \ B.edgeFinset).card
  have hm : E.map f \ H.edgeFinset = (E \ B.edgeFinset).map f := by
    rw [map_sdiff, map_edgeFinset H D]
    ext e
    have hs : E.map f ⊆ within G.edgeFinset D :=
      map_edgeFinset G D ▸ map_subset_map.mpr hE
    have h' (he : e ∈ E.map f) : e ∈ H.edgeFinset ↔ e ∈ within H.edgeFinset D :=
      ⟨fun hf => mem_within'.mpr ⟨hf, (mem_within'.mp (hs he)).2⟩,
        fun hf => (mem_within'.mp hf).1⟩
    simp only [mem_sdiff]
    exact and_congr_right fun he => not_congr (h' he)
  rw [hm, card_map]

private def compulsoryChoices {W : Type*} [Fintype W] (G H : SimpleGraph W) :
    Finset (Finset (Sym2 W)) :=
  G.edgeFinset.powerset.filter (fun E => H.edgeFinset ⊆ E ∧ (graph E).Connected)

private theorem mem_compulsoryChoices {W : Type*} [Fintype W] {G H : SimpleGraph W}
    {E : Finset (Sym2 W)} :
    E ∈ compulsoryChoices G H ↔ E ⊆ G.edgeFinset ∧ H.edgeFinset ⊆ E ∧ (graph E).Connected := by
  simp [compulsoryChoices]

private def compulsorySum {W : Type*} [Fintype W] (G H : SimpleGraph W) : ℤ :=
  ∑ E ∈ compulsoryChoices G H, (-1 : ℤ) ^ (E \ H.edgeFinset).card

private theorem compulsorySum_bound {W : Type*} [Fintype W] [Nonempty W]
    (G H : SimpleGraph W) (hle : H ≤ G) :
    (compulsorySum G H).natAbs ≤ spanningTreeCount G :=
  compulsory_signed_bound G H.edgeFinset (edgeFinset_mono hle)

private theorem signedConnected_induce (G H : SimpleGraph V) (D : Finset V)
    [Nonempty (D : Set V)] :
    compulsorySum (G.induce (D : Set V)) (H.induce (D : Set V)) =
      signedConnected G H.edgeFinset D := by
  let K := G.induce (D : Set V)
  let B := H.induce (D : Set V)
  let f := (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map
  have hKg : K.edgeFinset.map f = within G.edgeFinset D := map_edgeFinset G D
  have hBh : B.edgeFinset.map f = within H.edgeFinset D := map_edgeFinset H D
  have hlocal {E : Finset (Sym2 (D : Set V))} (hE : E ⊆ K.edgeFinset) :
      (graph E).Connected ↔ ((graph (E.map f)).induce (D : Set V)).Preconnected := by
    rw [induced_graph_eq G D E hE, connected_iff]
    exact ⟨And.left, fun h => ⟨h, inferInstance⟩⟩
  unfold compulsorySum signedConnected
  refine sum_nbij (fun E => E.map f) ?_ (fun _ _ _ _ h => map_injective f h) ?_ ?_
  · intro E hE
    obtain ⟨hs, hb, hc⟩ := mem_compulsoryChoices.mp hE
    exact mem_connectedChoices.mpr ⟨hKg ▸ map_subset_map.mpr hs,
      hBh ▸ map_subset_map.mpr hb, (hlocal hs).mp hc⟩
  · intro E hE
    obtain ⟨hs, hb, hc⟩ := mem_connectedChoices.mp hE
    obtain ⟨L, hL, rfl⟩ := subset_map_iff.mp (hKg.symm ▸ hs)
    exact ⟨L, mem_compulsoryChoices.mpr ⟨hL,
      map_subset_map.mp (hBh.symm ▸ hb), (hlocal hL).mpr hc⟩, rfl⟩
  · intro E hE
    have hs := (mem_compulsoryChoices.mp hE).1
    rw [optional_card_map G H D E hs]
    congr 1
    exact congrArg (fun deq : DecidableEq (Sym2 (D : Set V)) =>
      (@Finset.instSDiff _ deq).sdiff E B.edgeFinset |>.card) (Subsingleton.elim _ _)

theorem signedConnected_bound (G H : SimpleGraph V) (hHG : H ≤ G) {D : Finset V}
    (hD : D.Nonempty) :
    (signedConnected G H.edgeFinset D).natAbs ≤
      spanningTreeCount (G.induce (D : Set V)) := by
  let K := G.induce (D : Set V)
  let B := H.induce (D : Set V)
  have hle : B ≤ K := by
    intro a b hab
    exact hHG (induce_adj.mp hab)
  obtain ⟨x, hx⟩ := hD
  let hne : Nonempty (D : Set V) := ⟨⟨x, hx⟩⟩
  have hsum := @signedConnected_induce V _ G H D hne
  have hb := @compulsorySum_bound (D : Set V) _ hne K B hle
  exact (congrArg Int.natAbs hsum) ▸ hb

theorem spanningTreeCount_mono {G H : SimpleGraph V} (hle : G ≤ H) :
    spanningTreeCount G ≤ spanningTreeCount H := by
  apply card_le_card
  intro E hE
  obtain ⟨hE, ht⟩ := mem_filter.mp hE
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hE).trans
    (edgeFinset_mono hle)), ht⟩

end SigmaModel.LocPartitionProof



