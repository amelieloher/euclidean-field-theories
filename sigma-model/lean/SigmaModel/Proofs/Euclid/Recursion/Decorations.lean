module

public import SigmaModel.Proofs.Euclid.Recursion.OrderedPartitions
public import Mathlib.Data.Fintype.Option

/-!
# Direct and moving blocks of the chain rule
P2:L2625–2633. A direct parameter derivative must be a singleton.
The remaining blocks form the partition indexing the root recursion.
-/

public section

open Finset

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {n : ℕ} {L I : Type}
variable (e : Fin n ↪ L)

@[expose] def mappedBlock (c : OrderedFinpartition n) (i : Fin c.length) :=
  (orderedBlock c i).map e

theorem mappedBlock_injective (c : OrderedFinpartition n) :
    Function.Injective (mappedBlock e c) := fun _ _ h =>
  orderedBlock_injective c (Finset.map_injective e h)

theorem mappedBlock_nonempty (c : OrderedFinpartition n) (i : Fin c.length) :
    (mappedBlock e c i).Nonempty := (orderedBlock_nonempty c i).map

theorem mappedBlock_disjoint (c : OrderedFinpartition n) {i j : Fin c.length}
    (h : i ≠ j) : Disjoint (mappedBlock e c i) (mappedBlock e c j) := by
  exact (disjoint_map e).mpr (orderedBlock_disjoint c h)

theorem mappedBlock_cover (c : OrderedFinpartition n) {j : L}
    (hj : j ∈ univ.map e) : ∃ i, j ∈ mappedBlock e c i := by
  obtain ⟨k,_,rfl⟩ := mem_map.mp hj
  obtain ⟨i,hi⟩ := c.cover k
  exact ⟨i,mem_map.mpr ⟨k,(mem_orderedBlock c i k).mpr hi,rfl⟩⟩

theorem mappedBlock_subset (c : OrderedFinpartition n) (i : Fin c.length) :
    mappedBlock e c i ⊆ univ.map e := map_subset_map.mpr (subset_univ _)

variable [DecidableEq L]

variable (c : OrderedFinpartition n) (w : Fin c.length → Option I)

@[expose] def directIndices := univ.filter (fun i => w i = none)
@[expose] def movingIndices := univ.filter (fun i => w i ≠ none)

@[expose] def directSet : Finset L := (directIndices c w).biUnion (mappedBlock e c)

theorem direct_subset : directSet e c w ⊆ univ.map e := by
  intro j hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  exact mappedBlock_subset e c i hi

theorem moving_disjoint_direct {i : Fin c.length} (hi : w i ≠ none) :
    Disjoint (mappedBlock e c i) (directSet e c w) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨k,hk,hjk⟩ := mem_biUnion.mp hj'
  have hk' : w k = none := (mem_filter.mp hk).2
  exact Finset.disjoint_left.mp (mappedBlock_disjoint e c
    (show i ≠ k from fun h => hi (h ▸ hk'))) hj hjk

/-- The blocks with a moving coordinate partition the complement of the
direct parameter labels. -/
@[expose] def movingPartition : Finpartition (univ.map e \ directSet e c w) where
  parts := (movingIndices c w).image (mappedBlock e c)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact mappedBlock_disjoint e c (fun h => hne (congrArg _ h))
  sup_parts := by
    ext j
    rw [mem_sup, mem_sdiff]
    constructor
    · rintro ⟨B,hB,hj⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
      exact ⟨mappedBlock_subset e c i hj, fun h =>
        Finset.disjoint_left.mp (moving_disjoint_direct e c w (mem_filter.mp hi).2) hj h⟩
    · rintro ⟨hj,hD⟩
      obtain ⟨i,hi⟩ := mappedBlock_cover e c hj
      have hw : w i ≠ none := by
        intro he
        exact hD (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,hi⟩)
      exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hw⟩),hi⟩
  bot_notMem := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact (mappedBlock_nonempty e c i).ne_empty hi

@[expose] def movingEquiv : (movingIndices c w) ≃ (movingPartition e c w).parts :=
  Equiv.ofBijective (fun i => ⟨mappedBlock e c i.1, mem_image_of_mem _ i.2⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (mappedBlock_injective e c (congrArg Subtype.val h))
    · intro B
      obtain ⟨i,hi,hB⟩ := mem_image.mp B.2
      exact ⟨⟨i,hi⟩,Subtype.ext hB⟩)

@[expose] def movingComponent (B : (movingPartition e c w).parts) : I :=
  (w ((movingEquiv e c w).symm B).1).get (by
    have h := (mem_filter.mp ((movingEquiv e c w).symm B).2).2
    cases h' : w ((movingEquiv e c w).symm B).1 <;> simp_all)

theorem movingComponent_eq (i : (movingIndices c w)) :
    w i.1 = some (movingComponent e c w (movingEquiv e c w i)) := by
  simp only [movingComponent, Equiv.symm_apply_apply]
  exact (Option.some_get _).symm

/-- Direct blocks are singletons, so they are recovered from their union. -/
theorem directBlocks_eq (hv : ∀ i, w i = none → c.partSize i = 1) :
    (directIndices c w).image (mappedBlock e c) =
      (directSet e c w).image (fun j => {j}) := by
  ext B
  constructor
  · rintro hB
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
    have hcard : (mappedBlock e c i).card = 1 := by
      rw [mappedBlock, card_map, orderedBlock_card, hv i (mem_filter.mp hi).2]
    obtain ⟨j,hj⟩ := card_eq_one.mp hcard
    exact mem_image.mpr ⟨j,mem_biUnion.mpr ⟨i,hi,by simp [hj]⟩,hj.symm⟩
  · rintro hB
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hB
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hj
    have hcard : (mappedBlock e c i).card = 1 := by
      rw [mappedBlock, card_map, orderedBlock_card, hv i (mem_filter.mp hi).2]
    have heq : {j} = mappedBlock e c i :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hi') (by simp [hcard])
    exact mem_image.mpr ⟨i,hi,heq.symm⟩

theorem allBlocks_eq (hv : ∀ i, w i = none → c.partSize i = 1) :
    univ.image (mappedBlock e c) =
      (directSet e c w).image (fun j => {j}) ∪ (movingPartition e c w).parts := by
  rw [← directBlocks_eq e c w hv, movingPartition, ← image_union]
  congr 1
  ext i
  simp [directIndices,movingIndices, em]

abbrev DecoratedData (J : Finset L) (I : Type) :=
  Σ D : J.powerset, Σ P : Finpartition (J \ D.1), P.parts → I

@[expose] def decorationData : DecoratedData (univ.map e) I :=
  ⟨⟨directSet e c w, mem_powerset.mpr (direct_subset e c w)⟩,
    movingPartition e c w, movingComponent e c w⟩

private def dataBlocks {J : Finset L} (a : DecoratedData J I) : Finset (Finset L) :=
  a.1.1.image (fun j => {j}) ∪ a.2.1.parts

private theorem dataBlocks_eq (hv : ∀ i, w i = none → c.partSize i = 1) :
    dataBlocks (decorationData e c w) = univ.image (mappedBlock e c) :=
  (allBlocks_eq e c w hv).symm

private def dataCode {J : Finset L} (a : DecoratedData J I) (B : Finset L) : Option I :=
  if h : B ∈ a.2.1.parts then some (a.2.2 ⟨B,h⟩) else none

private theorem dataCode_eq (i : Fin c.length) :
    dataCode (decorationData e c w) (mappedBlock e c i) = w i := by
  by_cases hi : w i = none
  · have hnot : mappedBlock e c i ∉ (movingPartition e c w).parts := by
      intro h
      obtain ⟨j,hj,heq⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2 ((mappedBlock_injective e c heq).symm ▸ hi)
    simp [dataCode, decorationData, hi, hnot]
  · let j : movingIndices c w := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hmem : mappedBlock e c i ∈ (movingPartition e c w).parts :=
      mem_image_of_mem _ j.2
    rw [dataCode]
    change (if h : mappedBlock e c i ∈ (movingPartition e c w).parts then
      some (movingComponent e c w ⟨mappedBlock e c i,h⟩) else none) = w i
    rw [dite_eq_left hmem]
    exact (movingComponent_eq e c w j).symm

/-- The full ordered partition and its moving choices are determined by
the direct labels, the remaining unordered blocks, and their components. -/
theorem decoration_injective :
    Function.Injective (fun a : {a : Σ c : OrderedFinpartition n,
      Fin c.length → Option I // ∀ i, a.2 i = none → a.1.partSize i = 1} =>
      decorationData e a.1.1 a.1.2) := by
  rintro ⟨⟨c,w⟩,hc⟩ ⟨⟨c',w'⟩,hc'⟩ h
  change decorationData e c w = decorationData e c' w' at h
  have hb := congrArg dataBlocks h
  rw [dataBlocks_eq e c w hc, dataBlocks_eq e c' w' hc'] at hb
  have hcc : c = c' := by
    apply orderedParts_injective
    apply Finset.image_injective (Finset.map_injective e)
    rw [image_image, image_image]
    exact hb
  subst c'
  have hw : w = w' := by
    funext i
    have heq := congrArg (fun a => dataCode a (mappedBlock e c i)) h
    rwa [dataCode_eq, dataCode_eq] at heq
  subst w'
  rfl

end

end SigmaModel.EuclidRecursion

