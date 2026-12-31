module

public import SigmaModel.Defs.Loc.Regions
public import SigmaModel.Proofs.Bg.Polymer.Tree.Edges

/-!
The connected grouping for `LocCoverPartition` (L2904–L2909), with compulsory edges.
This extends the edge-set grouping in `SigmaModel/Proofs/Bg/Polymer/Tree/GraphExpansion.lean`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace SigmaModel.LocPartitionProof

open Finset SimpleGraph Bg.Polymer.TreeEdges

variable {V : Type}

def within (E : Finset (Sym2 V)) (D : Finset V) : Finset (Sym2 V) :=
  E.filter (fun e => ∀ x ∈ e, x ∈ D)

theorem mem_within {E : Finset (Sym2 V)} {D : Finset V} {x y : V} :
    s(x, y) ∈ within E D ↔ s(x, y) ∈ E ∧ x ∈ D ∧ y ∈ D := by
  simp [within, Sym2.mem_iff, or_imp, forall_and]

theorem within_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) (D : Finset V) :
    within E D ⊆ within F D :=
  filter_subset_filter _ h

theorem within_subset (E : Finset (Sym2 V)) (D : Finset V) : within E D ⊆ E :=
  filter_subset _ _

theorem mem_within' {E : Finset (Sym2 V)} {D : Finset V} {e : Sym2 V} :
    e ∈ within E D ↔ e ∈ E ∧ ∀ x ∈ e, x ∈ D := mem_filter

variable [Fintype V]

theorem mem_partitions {D : Finset V} {π : Finset (Finset V)} :
    π ∈ locPartitions D ↔
      (∀ C ∈ π, C.Nonempty) ∧ (π : Set (Finset V)).PairwiseDisjoint id ∧
        π.biUnion id = D := by
  simp [locPartitions]

theorem part_subset {D : Finset V} {π : Finset (Finset V)}
    (hπ : π ∈ locPartitions D) {C : Finset V} (hC : C ∈ π) : C ⊆ D :=
  (mem_partitions.mp hπ).2.2 ▸ subset_biUnion_of_mem id hC

private def block (D : Finset V) (E : Finset (Sym2 V)) (x : V) : Finset V :=
  D.filter ((graph E).Reachable x)

private def blocks (D : Finset V) (E : Finset (Sym2 V)) : Finset (Finset V) :=
  D.image (block D E)

omit [Fintype V] in
private theorem mem_block {D : Finset V} {E : Finset (Sym2 V)} {x y : V} :
    y ∈ block D E x ↔ y ∈ D ∧ (graph E).Reachable x y := by simp [block]

omit [Fintype V] in
private theorem root_mem_block {D : Finset V} (E : Finset (Sym2 V)) {x : V}
    (hx : x ∈ D) : x ∈ block D E x :=
  mem_block.mpr ⟨hx, Reachable.refl _⟩

omit [Fintype V] in
private theorem block_eq {D : Finset V} {E : Finset (Sym2 V)} {x y : V}
    (h : (graph E).Reachable x y) : block D E x = block D E y := by
  ext z
  simp only [mem_block]
  exact and_congr_right (fun _ => ⟨h.symm.trans, h.trans⟩)

omit [Fintype V] in
private theorem same_block_of_mem {D C : Finset V} {E : Finset (Sym2 V)}
    (hC : C ∈ blocks D E) {x : V} (hx : x ∈ C) : block D E x = C := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hC
  exact block_eq (mem_block.mp hx).2.symm

private theorem blocks_mem_partitions (D : Finset V) (E : Finset (Sym2 V)) :
    blocks D E ∈ locPartitions D := by
  apply mem_partitions.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    exact ⟨x, root_mem_block E hx⟩
  · intro C hC C' hC' hn
    refine disjoint_left.mpr (fun x hx hx' => hn ?_)
    rw [← same_block_of_mem hC hx, ← same_block_of_mem hC' hx']
  · ext x
    rw [mem_biUnion]
    refine ⟨?_, fun hx => ⟨block D E x, mem_image_of_mem _ hx, root_mem_block E hx⟩⟩
    rintro ⟨C, hC, hx⟩
    obtain ⟨y, _, rfl⟩ := mem_image.mp hC
    exact (mem_block.mp hx).1

/-- Edge choices with (F) compulsory and the remaining edges carrying a minus sign. -/
def connectedChoices (G : SimpleGraph V) (F : Finset (Sym2 V)) (D : Finset V) :
    Finset (Finset (Sym2 V)) :=
  (within G.edgeFinset D).powerset.filter
    (fun E => within F D ⊆ E ∧ ((graph E).induce (D : Set V)).Preconnected)

theorem mem_connectedChoices {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {E : Finset (Sym2 V)} :
    E ∈ connectedChoices G F D ↔ E ⊆ within G.edgeFinset D ∧
      within F D ⊆ E ∧ ((graph E).induce (D : Set V)).Preconnected := by
  simp [connectedChoices]

def signedConnected (G : SimpleGraph V) (F : Finset (Sym2 V)) (D : Finset V) : ℤ :=
  ∑ E ∈ connectedChoices G F D, (-1 : ℤ) ^ (E \ F).card

private theorem block_choices {G : SimpleGraph V} {F E : Finset (Sym2 V)} {D C : Finset V}
    (hE : E ⊆ within G.edgeFinset D) (hF : within F D ⊆ E) (hC : C ∈ blocks D E) :
    within E C ∈ connectedChoices G F C := by
  have hs : E ⊆ G.edgeFinset := hE.trans (within_subset _ _)
  have hCsub := part_subset (blocks_mem_partitions D E) hC
  refine mem_connectedChoices.mpr ⟨within_mono hs C, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hf, hx, hy⟩ := mem_within.mp he
      exact mem_within.mpr ⟨hF (mem_within.mpr ⟨hf, hCsub hx, hCsub hy⟩), hx, hy⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp hC
    intro x y
    have hx := (mem_block.mp x.property).2
    have hy := (mem_block.mp y.property).2
    have h : ∀ {z}, (graph E).Reachable r z → ∃ hz : z ∈ block D E r,
        ((graph (within E (block D E r))).induce (block D E r : Set V)).Reachable
          ⟨r, root_mem_block E hr⟩ ⟨z, hz⟩ := by
      intro z hz
      rw [reachable_iff_reflTransGen] at hz
      induction hz with
      | refl => exact ⟨root_mem_block E hr, Reachable.refl _⟩
      | @tail a b hra hab ih =>
        obtain ⟨ha, hreach⟩ := ih
        have he := (graph_adj hs).mp hab
        have hb := mem_block.mpr
          ⟨(mem_within.mp (hE he)).2.2, (mem_block.mp ha).2.trans hab.reachable⟩
        have hab' : ((graph (within E (block D E r))).induce
            (block D E r : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
          (graph_adj (G := G) ((within_subset _ _).trans hs)).mpr
            (mem_within.mpr ⟨he, ha, hb⟩)
        exact ⟨hb, hreach.trans hab'.reachable⟩
    obtain ⟨_, h₁⟩ := h hx
    obtain ⟨_, h₂⟩ := h hy
    exact h₁.symm.trans h₂

/-- Every compulsory edge whose endpoints are selected lies in one block. -/
def edgesStay (F : Finset (Sym2 V)) (D : Finset V) (π : Finset (Finset V)) : Prop :=
  within F D ⊆ π.biUnion (within F)

private theorem blocks_edgesStay {G : SimpleGraph V} {D : Finset V} {F E : Finset (Sym2 V)}
    (hE : E ⊆ within G.edgeFinset D) (hF : within F D ⊆ E) :
    edgesStay F D (blocks D E) := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hf, hx, hy⟩ := mem_within.mp he
    have hxy := (graph_adj (hE.trans (within_subset _ _))).mpr (hF he)
    exact mem_biUnion.mpr ⟨block D E x, mem_image_of_mem _ hx, mem_within.mpr
      ⟨hf, root_mem_block E hx, mem_block.mpr ⟨hy, hxy.reachable⟩⟩⟩

private def glue (π : Finset (Finset V)) (f : (C : Finset V) → C ∈ π → Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  π.attach.biUnion (fun C => f C.val C.property)

omit [Fintype V] in
private theorem mem_glue {π : Finset (Finset V)}
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ glue π f ↔ ∃ C, ∃ hC : C ∈ π, e ∈ f C hC := by
  simp [glue, Subtype.exists]

private theorem glue_split {G : SimpleGraph V} {D : Finset V} {E : Finset (Sym2 V)}
    (hE : E ⊆ within G.edgeFinset D) : glue (blocks D E) (fun C _ => within E C) = E := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_glue]
    constructor
    · rintro ⟨_, _, h⟩
      exact (mem_within.mp h).1
    · intro he
      have ⟨_, hx, hy⟩ := mem_within.mp (hE he)
      have hxy := (graph_adj (hE.trans (within_subset _ _))).mpr he
      exact ⟨block D E x, mem_image_of_mem _ hx, mem_within.mpr
        ⟨he, root_mem_block E hx, mem_block.mpr ⟨hy, hxy.reachable⟩⟩⟩

private theorem glue_subset {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {π : Finset (Finset V)} (hπ : π ∈ locPartitions D)
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)}
    (hf : f ∈ π.pi (connectedChoices G F)) : glue π f ⊆ within G.edgeFinset D := by
  intro e he
  obtain ⟨C, hC, he⟩ := mem_glue.mp he
  have h := (mem_connectedChoices.mp (mem_pi.mp hf C hC)).1 he
  exact mem_within'.mpr ⟨(mem_within'.mp h).1,
    fun x hx => part_subset hπ hC ((mem_within'.mp h).2 x hx)⟩

private theorem glue_superset {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {π : Finset (Finset V)} (hπ : edgesStay F D π)
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)}
    (hf : f ∈ π.pi (connectedChoices G F)) : within F D ⊆ glue π f := by
  intro e he
  obtain ⟨C, hC, he⟩ := mem_biUnion.mp (hπ he)
  exact mem_glue.mpr ⟨C, hC, (mem_connectedChoices.mp (mem_pi.mp hf C hC)).2.1 he⟩

private theorem split_glue {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {π : Finset (Finset V)} (hπ : π ∈ locPartitions D)
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)}
    (hf : f ∈ π.pi (connectedChoices G F)) {C : Finset V} (hC : C ∈ π) :
    within (glue π f) C = f C hC := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_within, mem_glue]
    constructor
    · rintro ⟨⟨B, hB, he⟩, hx, _⟩
      have hxB := (mem_within.mp ((mem_connectedChoices.mp (mem_pi.mp hf B hB)).1 he)).2.1
      have hBC : B = C := by
        by_contra hn
        exact disjoint_left.mp ((mem_partitions.mp hπ).2.1 hB hC hn) hxB hx
      subst B
      exact he
    · intro he
      exact ⟨⟨C, hC, he⟩,
        (mem_within.mp ((mem_connectedChoices.mp (mem_pi.mp hf C hC)).1 he)).2⟩

private theorem block_glue {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {π : Finset (Finset V)} (hπ : π ∈ locPartitions D)
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)}
    (hf : f ∈ π.pi (connectedChoices G F))
    {C : Finset V} (hC : C ∈ π) {x : V} (hx : x ∈ C) :
    block D (glue π f) x = C := by
  ext y
  rw [mem_block]
  constructor
  · rintro ⟨hy, h⟩
    clear hy
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hx
    | @tail u v _ huv hu =>
      have hsub := (glue_subset hπ hf).trans (within_subset _ _)
      obtain ⟨B, hB, he⟩ := mem_glue.mp ((graph_adj hsub).mp huv)
      obtain ⟨_, huB, hvB⟩ := mem_within.mp ((mem_connectedChoices.mp (mem_pi.mp hf B hB)).1 he)
      have hBC : B = C := by
        by_contra hn
        exact disjoint_left.mp ((mem_partitions.mp hπ).2.1 hB hC hn) huB hu
      exact hBC ▸ hvB
  · intro hy
    let H := graph (f C hC)
    let φ : H.induce (C : Set V) →g H := ⟨Subtype.val, fun h => h⟩
    have h := ((mem_connectedChoices.mp (mem_pi.mp hf C hC)).2.2 ⟨x, hx⟩ ⟨y, hy⟩).map φ
    exact ⟨part_subset hπ hC hy, h.mono (graph_mono (fun _ he => mem_glue.mpr ⟨C, hC, he⟩))⟩

private theorem blocks_glue {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {π : Finset (Finset V)} (hπ : π ∈ locPartitions D)
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)}
    (hf : f ∈ π.pi (connectedChoices G F)) : blocks D (glue π f) = π := by
  obtain ⟨hne, _, hu⟩ := mem_partitions.mp hπ
  ext C
  constructor
  · intro hC
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    have hx' : x ∈ π.biUnion id := hu ▸ hx
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx'
    rwa [block_glue hπ hf hB hxB]
  · intro hC
    obtain ⟨x, hx⟩ := hne C hC
    exact mem_image.mpr ⟨x, part_subset hπ hC hx, block_glue hπ hf hC hx⟩

private theorem card_glue_sdiff {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {D : Finset V} {π : Finset (Finset V)} (hπ : π ∈ locPartitions D)
    {f : (C : Finset V) → C ∈ π → Finset (Sym2 V)}
    (hf : f ∈ π.pi (connectedChoices G F)) :
    (glue π f \ F).card = ∑ C ∈ π.attach, (f C.val C.property \ F).card := by
  have h : glue π f \ F = π.attach.biUnion (fun C => f C.val C.property \ F) := by
    ext e
    simp [glue, and_comm, exists_and_left]
  rw [h]
  apply card_biUnion
  intro B _ C _ hn
  refine disjoint_left.mpr (fun e he he' => ?_)
  induction e using Sym2.ind with
  | _ x y =>
    have hx := (mem_within.mp ((mem_connectedChoices.mp
      (mem_pi.mp hf B.val B.property)).1 (mem_sdiff.mp he).1)).2.1
    have hx' := (mem_within.mp ((mem_connectedChoices.mp
      (mem_pi.mp hf C.val C.property)).1 (mem_sdiff.mp he').1)).2.1
    exact disjoint_left.mp
      ((mem_partitions.mp hπ).2.1 B.property C.property (fun heq => hn (Subtype.ext heq))) hx hx'

private theorem sum_block_fiber (G : SimpleGraph V) (F : Finset (Sym2 V))
    (D : Finset V) (π : Finset (Finset V))
    (hπ : π ∈ locPartitions D) (hstay : edgesStay F D π) :
    (∑ E ∈ ((within G.edgeFinset D).powerset.filter (fun E => within F D ⊆ E)).filter
        (fun E => blocks D E = π), (-1 : ℤ) ^ (E \ F).card) =
      ∏ C ∈ π, signedConnected G F C := by
  simp_rw [signedConnected]
  rw [prod_sum]
  refine sum_bij' (fun E _ C _ => within E C) (fun f _ => glue π f) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨he, rfl⟩ := mem_filter.mp hE
    obtain ⟨hsub, hsup⟩ := mem_filter.mp he
    exact mem_pi.mpr (fun C hC => block_choices (mem_powerset.mp hsub) hsup hC)
  · intro f hf
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (glue_subset hπ hf), glue_superset hstay hf⟩, blocks_glue hπ hf⟩
  · intro E hE
    obtain ⟨he, rfl⟩ := mem_filter.mp hE
    exact glue_split (mem_powerset.mp (mem_filter.mp he).1)
  · intro f hf
    funext C hC
    exact split_glue hπ hf hC
  · intro E hE
    obtain ⟨he, rfl⟩ := mem_filter.mp hE
    obtain ⟨hsub, hsup⟩ := mem_filter.mp he
    have hs := glue_split (mem_powerset.mp hsub)
    have hp : (fun C _ => within E C) ∈ (blocks D E).pi (connectedChoices G F) :=
      mem_pi.mpr (fun C hC => block_choices (mem_powerset.mp hsub) hsup hC)
    rw [prod_pow_eq_pow_sum, ← card_glue_sdiff hπ hp, hs]

theorem sum_edges_by_partition (G : SimpleGraph V) (F : Finset (Sym2 V)) (D : Finset V) :
    (∑ E ∈ (within G.edgeFinset D).powerset.filter (fun E => within F D ⊆ E),
      (-1 : ℤ) ^ (E \ F).card) =
      ∑ π ∈ (locPartitions D).filter (edgesStay F D),
        ∏ C ∈ π, signedConnected G F C := by
  rw [← sum_fiberwise_of_maps_to (t := (locPartitions D).filter (edgesStay F D))
    (g := blocks D) (fun E hE => by
      obtain ⟨hs, hf⟩ := mem_filter.mp hE
      exact mem_filter.mpr
        ⟨blocks_mem_partitions D E, blocks_edgesStay (mem_powerset.mp hs) hf⟩)]
  exact sum_congr rfl (fun π hπ => sum_block_fiber G F D π
    (mem_filter.mp hπ).1 (mem_filter.mp hπ).2)

omit [Fintype V] in
theorem edgesStay_iff_exists (F : Finset (Sym2 V)) (D : Finset V)
    (π : Finset (Finset V)) :
    edgesStay F D π ↔ ∀ e ∈ within F D, ∃ C ∈ π, e ∈ within F C := by
  simp only [edgesStay, Finset.subset_iff, mem_biUnion]

private theorem sum_optional (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (D : Finset V) (hF : F ⊆ G.edgeFinset) :
    (∑ E ∈ (within G.edgeFinset D).powerset.filter (fun E => within F D ⊆ E),
      (-1 : ℤ) ^ (E \ F).card) =
      if (within G.edgeFinset D \ within F D).Nonempty then 0 else 1 := by
  rw [← alternating_powerset]
  refine sum_nbij' (fun E => E \ within F D) (fun E => E ∪ within F D) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hE).1) le_rfl)
  · intro E hE
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      ((mem_powerset.mp hE).trans sdiff_subset) (within_mono hF D)), subset_union_right⟩
  · intro E hE
    exact sdiff_union_of_subset (mem_filter.mp hE).2
  · intro E hE
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint
      (disjoint_of_subset_left (mem_powerset.mp hE) sdiff_disjoint)]
  · intro E hE
    have hs (e : Sym2 V) (he : e ∈ E) : e ∈ F ↔ e ∈ within F D := by
      have h := (mem_within'.mp (mem_powerset.mp (mem_filter.mp hE).1 he)).2
      exact ⟨fun hF' => mem_within'.mpr ⟨hF', h⟩, fun hf => (mem_within'.mp hf).1⟩
    have heq : E \ F = E \ within F D := by
      ext e
      simp only [mem_sdiff]
      exact and_congr_right (fun he => not_congr (hs e he))
    rw [heq]

theorem hardCore_edges_by_partition (G : SimpleGraph V) (F : Finset (Sym2 V))
    (D : Finset V) (hf : F ⊆ G.edgeFinset) :
    (if ∃ e ∈ within G.edgeFinset D, e ∉ within F D then 0 else 1 : ℤ) =
      ∑ π ∈ (locPartitions D).filter (edgesStay F D),
        ∏ C ∈ π, signedConnected G F C := by
  have h : (∃ e ∈ within G.edgeFinset D, e ∉ within F D) ↔
      (within G.edgeFinset D \ within F D).Nonempty :=
    ⟨fun ⟨e, h₁, h₂⟩ => ⟨e, mem_sdiff.mpr ⟨h₁, h₂⟩⟩,
      fun ⟨e, he⟩ => ⟨e, (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩⟩
  rw [if_congr h rfl rfl]
  exact (sum_optional G F D hf).symm.trans (sum_edges_by_partition G F D)

end SigmaModel.LocPartitionProof


