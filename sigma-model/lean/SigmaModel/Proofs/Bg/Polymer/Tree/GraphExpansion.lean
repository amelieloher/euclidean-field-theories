module

public import SigmaModel.Proofs.Bg.Polymer.Tree.Edges

/-! Connected-component grouping for `UrsellGraphExpansion` (L1712, L2906–2909). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg

open Polymer Polymer.TreeEdges Finset SimpleGraph

variable {V : Type*} [Fintype V]

private def within (E : Finset (Sym2 V)) (D : Finset V) : Finset (Sym2 V) :=
  E.filter (fun e => ∀ x ∈ e, x ∈ D)

private theorem mem_within {E : Finset (Sym2 V)} {D : Finset V} {x y : V} :
    s(x, y) ∈ within E D ↔ s(x, y) ∈ E ∧ x ∈ D ∧ y ∈ D := by
  simp [within, Sym2.mem_iff, or_imp, forall_and]

private def block (E : Finset (Sym2 V)) (x : V) : Finset V :=
  univ.filter ((graph E).Reachable x)

private theorem mem_block {E : Finset (Sym2 V)} {x y : V} :
    y ∈ block E x ↔ (graph E).Reachable x y := by simp [block]

private def blocks (E : Finset (Sym2 V)) : Finset (Finset V) :=
  univ.image (block E)

private theorem root_mem_block (E : Finset (Sym2 V)) (x : V) : x ∈ block E x :=
  mem_block.mpr (Reachable.refl _)

private theorem block_eq {E : Finset (Sym2 V)} {x y : V} (h : (graph E).Reachable x y) :
    block E x = block E y := by
  ext z
  simp only [mem_block]
  exact ⟨h.symm.trans, h.trans⟩

private theorem same_block_of_mem {E : Finset (Sym2 V)} {D : Finset V}
    (hD : D ∈ blocks E) {x : V} (hx : x ∈ D) : block E x = D := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hD
  exact block_eq (mem_block.mp hx).symm

private def partitions (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  univ.filter (fun π => (∀ D ∈ π, D.Nonempty) ∧ pairwiseDisjoint id π ∧
    π.biUnion id = univ)

private theorem blocks_mem_partitions (E : Finset (Sym2 V)) : blocks E ∈ partitions V := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨x, _, rfl⟩ := mem_image.mp hD
    exact ⟨x, root_mem_block E x⟩
  · intro D hD D' hD' hn
    refine disjoint_left.mpr (fun x hx hx' => hn ?_)
    rw [← same_block_of_mem hD hx, ← same_block_of_mem hD' hx']
  · apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨block E x, mem_image_of_mem _ (mem_univ _), root_mem_block E x⟩

private def choices (G : SimpleGraph V) (D : Finset V) : Finset (Finset (Sym2 V)) :=
  (within G.edgeFinset D).powerset.filter
    (fun E => ((graph E).induce (D : Set V)).Preconnected)

private theorem mem_choices {G : SimpleGraph V} {D : Finset V} {E : Finset (Sym2 V)} :
    E ∈ choices G D ↔ E ⊆ within G.edgeFinset D ∧
      ((graph E).induce (D : Set V)).Preconnected := by simp [choices]

private theorem within_mem_choices {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) {D : Finset V} (hD : D ∈ blocks E) :
    within E D ∈ choices G D := by
  refine mem_choices.mpr ⟨filter_subset_filter _ hE, ?_⟩
  obtain ⟨r, _, hr⟩ := mem_image.mp hD
  have hset : (D : Set V) = ((graph E).connectedComponentMk r).supp := by
    ext x
    rw [Finset.mem_coe, ← hr, mem_block, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq, reachable_comm]
  have hgraph : (graph (within E D)).induce (D : Set V) = (graph E).induce (D : Set V) := by
    ext x y
    change (graph (within E D)).Adj x.val y.val ↔ (graph E).Adj x.val y.val
    rw [graph_adj (E := within E D) ((filter_subset _ _).trans hE), graph_adj hE, mem_within]
    exact and_iff_left ⟨x.property, y.property⟩
  rw [hgraph, hset]
  exact ((graph E).connectedComponentMk r).connected_toSimpleGraph.preconnected

private theorem ursell_block (G : SimpleGraph V) (D : Finset V) :
    ursell (G.induce (D : Set V)) = ∑ E ∈ choices G D, (-1 : ℤ) ^ E.card := by
  let I := G.induce (D : Set V)
  let f := (Function.Embedding.subtype (fun x => x ∈ (D : Set V))).sym2Map
  have hf (x y : (D : Set V)) : f s(x, y) = s(x.val, y.val) := rfl
  have hm : I.edgeFinset.map f = within G.edgeFinset D := by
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
  have hlocal {E : Finset (Sym2 (D : Set V))} (hE : E ⊆ I.edgeFinset) :
      (graph E).Preconnected ↔ ((graph (E.map f)).induce (D : Set V)).Preconnected := by
    have hsub : E.map f ⊆ G.edgeFinset :=
      (Finset.map_subset_map.mpr hE).trans (hm ▸ filter_subset _ _)
    have hgraph : graph E = (graph (E.map f)).induce (D : Set V) := by
      ext x y
      change (graph E).Adj x y ↔ (graph (E.map f)).Adj x.val y.val
      rw [graph_adj hE, graph_adj hsub, ← hf, Finset.mem_map']
    rw [hgraph]
  unfold ursell
  refine sum_nbij (fun E => E.map f) ?_ (fun _ _ _ _ h => map_injective f h) ?_ ?_
  · intro E hE
    obtain ⟨hE, hc⟩ := mem_filter.mp hE
    have hs := mem_powerset.mp hE
    refine mem_choices.mpr ⟨hm ▸ map_subset_map.mpr hs, (hlocal hs).mp (fun x y => ?_)⟩
    exact (reachable_iff hs x y).mpr (hc x y)
  · intro E hE
    obtain ⟨hE, hc⟩ := mem_choices.mp hE
    obtain ⟨A, hA, rfl⟩ := subset_map_iff.mp (hm.symm ▸ hE)
    refine ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hA, fun x y => ?_⟩, rfl⟩
    exact (reachable_iff hA x y).mp ((hlocal hA).mpr hc x y)
  · intro E _
    rw [card_map]


private def glue (π : Finset (Finset V)) (F : (D : Finset V) → D ∈ π → Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  π.attach.biUnion (fun D => F D.val D.property)

omit [Fintype V] in
private theorem mem_glue {π : Finset (Finset V)} {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)}
    {e : Sym2 V} : e ∈ glue π F ↔ ∃ D, ∃ hD : D ∈ π, e ∈ F D hD := by
  simp [glue, Finset.mem_biUnion, Subtype.exists]

private theorem glue_split {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) : glue (blocks E) (fun D _ => within E D) = E := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_glue]
    constructor
    · rintro ⟨_, _, h⟩
      exact (mem_within.mp h).1
    · intro he
      exact ⟨block E x, mem_image_of_mem _ (mem_univ _), mem_within.mpr
        ⟨he, root_mem_block E x, mem_block.mpr ((graph_adj hE).mpr he).reachable⟩⟩

private theorem block_data {G : SimpleGraph V} {π : Finset (Finset V)}
    {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)} (hF : F ∈ π.pi (choices G))
    {D : Finset V} (hD : D ∈ π) : F D hD ⊆ within G.edgeFinset D ∧
      ((graph (F D hD)).induce (D : Set V)).Preconnected :=
  mem_choices.mp (mem_pi.mp hF D hD)

private theorem glue_subset {G : SimpleGraph V} {π : Finset (Finset V)}
    {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)} (hF : F ∈ π.pi (choices G)) :
    glue π F ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨D, hD, h⟩ := mem_glue.mp he
  exact filter_subset _ _ (block_data hF hD |>.1 h)

private theorem split_glue {G : SimpleGraph V} {π : Finset (Finset V)}
    (hπ : pairwiseDisjoint id π) {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)}
    (hF : F ∈ π.pi (choices G)) {D : Finset V} (hD : D ∈ π) :
    within (glue π F) D = F D hD := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_within, mem_glue]
    constructor
    · rintro ⟨⟨C, hC, he⟩, hx, _⟩
      have hxC := (mem_within.mp ((block_data hF hC).1 he)).2.1
      have hCD : C = D := by
        by_contra hn
        exact disjoint_left.mp (hπ C hC D hD hn) hxC hx
      subst C
      exact he
    · intro he
      exact ⟨⟨D, hD, he⟩, (mem_within.mp ((block_data hF hD).1 he)).2⟩

private theorem block_glue {G : SimpleGraph V} {π : Finset (Finset V)}
    (hπ : pairwiseDisjoint id π) {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)}
    (hF : F ∈ π.pi (choices G)) {D : Finset V} (hD : D ∈ π) {x : V} (hx : x ∈ D) :
    block (glue π F) x = D := by
  ext y
  rw [mem_block]
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hx
    | @tail u v _ huv hu =>
      obtain ⟨C, hC, he⟩ := mem_glue.mp ((graph_adj (glue_subset hF)).mp huv)
      obtain ⟨_, huC, hvC⟩ := mem_within.mp ((block_data hF hC).1 he)
      have hCD : C = D := by
        by_contra hn
        exact disjoint_left.mp (hπ C hC D hD hn) huC hu
      exact hCD ▸ hvC
  · intro hy
    let H := graph (F D hD)
    let φ : H.induce (D : Set V) →g H := ⟨Subtype.val, fun h => h⟩
    have h := ((block_data hF hD).2 ⟨x, hx⟩ ⟨y, hy⟩).map φ
    exact h.mono (graph_mono (fun _ he => mem_glue.mpr ⟨D, hD, he⟩))

private theorem blocks_glue {G : SimpleGraph V} {π : Finset (Finset V)}
    (hπ : π ∈ partitions V) {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)}
    (hF : F ∈ π.pi (choices G)) : blocks (glue π F) = π := by
  obtain ⟨_, hne, hd, hu⟩ := mem_filter.mp hπ
  ext D
  constructor
  · intro hD
    obtain ⟨x, _, rfl⟩ := mem_image.mp hD
    have hx : x ∈ π.biUnion id := hu ▸ mem_univ _
    obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx
    rwa [block_glue hd hF hC hxC]
  · intro hD
    obtain ⟨x, hx⟩ := hne D hD
    exact mem_image.mpr ⟨x, mem_univ _, block_glue hd hF hD hx⟩

private theorem card_glue {G : SimpleGraph V} {π : Finset (Finset V)}
    (hπ : pairwiseDisjoint id π) {F : (D : Finset V) → D ∈ π → Finset (Sym2 V)}
    (hF : F ∈ π.pi (choices G)) : (glue π F).card = ∑ D ∈ π.attach, (F D.val D.property).card := by
  apply card_biUnion
  intro C _ D _ hn
  refine disjoint_left.mpr (fun e he he' => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    have hx := (mem_within.mp ((block_data hF C.property).1 he)).2.1
    have hx' := (mem_within.mp ((block_data hF D.property).1 he')).2.1
    exact disjoint_left.mp
      (hπ C.val C.property D.val D.property (fun h => hn (Subtype.ext h))) hx hx'

private theorem sum_block_fiber (G : SimpleGraph V) (π : Finset (Finset V))
    (hπ : π ∈ partitions V) :
    (∑ E ∈ G.edgeFinset.powerset.filter (fun E => blocks E = π), (-1 : ℤ) ^ E.card) =
      ∏ D ∈ π, ursell (G.induce (D : Set V)) := by
  obtain ⟨_, _, hd, _⟩ := mem_filter.mp hπ
  simp_rw [ursell_block]
  rw [Finset.prod_sum]
  refine sum_bij' (fun E _ D _ => within E D) (fun F _ => glue π F) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨he, hπE⟩ := mem_filter.mp hE
    exact mem_pi.mpr (fun D hD => within_mem_choices (mem_powerset.mp he) (hπE ▸ hD))
  · intro F hF
    exact mem_filter.mpr ⟨mem_powerset.mpr (glue_subset hF), blocks_glue hπ hF⟩
  · intro E hE
    obtain ⟨he, hπE⟩ := mem_filter.mp hE
    exact hπE ▸ glue_split (mem_powerset.mp he)
  · intro F hF
    funext D hD
    exact split_glue hd hF hD
  · intro E hE
    obtain ⟨he, hπE⟩ := mem_filter.mp hE
    have hs := glue_split (mem_powerset.mp he)
    subst π
    have hp : (fun D _ => within E D) ∈ (blocks E).pi (choices G) :=
      mem_pi.mpr (fun D hD => within_mem_choices (mem_powerset.mp he) hD)
    rw [Finset.prod_pow_eq_pow_sum, ← card_glue hd hp, hs]

theorem UrsellGraphExpansion.proof : UrsellGraphExpansion.Stmt := by
  intro V _ G
  rw [← alternating_powerset, ← Finset.sum_fiberwise_of_maps_to
    (t := partitions V) (g := blocks) (fun E _ => blocks_mem_partitions E)]
  exact sum_congr rfl (sum_block_fiber G)

end SigmaModel.Bg
