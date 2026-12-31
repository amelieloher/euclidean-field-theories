module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Finset.Sort

/-!
# Ordered and unordered partitions in the chain rule
P2:L2625–2633. The ordinary Faà di Bruno formula uses ordered partitions.
The response recursion uses unordered blocks of labelled occurrences.
-/

public section

open Finset

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {n : ℕ}

@[expose] def orderedBlock (c : OrderedFinpartition n) (i : Fin c.length) :
    Finset (Fin n) := univ.image (c.emb i)

theorem mem_orderedBlock (c : OrderedFinpartition n) (i : Fin c.length) (j : Fin n) :
    j ∈ orderedBlock c i ↔ j ∈ Set.range (c.emb i) := by
  simp [orderedBlock]

theorem orderedBlock_card (c : OrderedFinpartition n) (i : Fin c.length) :
    (orderedBlock c i).card = c.partSize i := by
  rw [orderedBlock, card_image_of_injective _ (c.emb_strictMono i).injective]
  simp

theorem orderedBlock_nonempty (c : OrderedFinpartition n) (i : Fin c.length) :
    (orderedBlock c i).Nonempty := by
  rw [← card_pos, orderedBlock_card]
  exact c.partSize_pos i

theorem orderedBlock_disjoint (c : OrderedFinpartition n) {i j : Fin c.length}
    (h : i ≠ j) : Disjoint (orderedBlock c i) (orderedBlock c j) := by
  rw [Finset.disjoint_left]
  intro k hi hj
  exact Set.disjoint_left.mp (c.disjoint (Set.mem_univ i) (Set.mem_univ j) h)
    ((mem_orderedBlock _ _ _).mp hi) ((mem_orderedBlock _ _ _).mp hj)

theorem orderedBlock_injective (c : OrderedFinpartition n) :
    Function.Injective (orderedBlock c) := by
  intro i j h
  by_contra hne
  obtain ⟨k,hk⟩ := orderedBlock_nonempty c i
  exact Finset.disjoint_left.mp (orderedBlock_disjoint c hne) hk (h ▸ hk)

/-- The maximum of each unordered block is its last ordered entry. -/
theorem orderedBlock_max (c : OrderedFinpartition n) (i : Fin c.length) :
    (orderedBlock c i).max' (orderedBlock_nonempty c i) =
      c.emb i ⟨c.partSize i - 1, Nat.sub_one_lt_of_lt (c.partSize_pos i)⟩ := by
  apply le_antisymm
  · obtain ⟨j,hj⟩ := (mem_orderedBlock c i _).mp
      (max'_mem _ (orderedBlock_nonempty _ _))
    rw [← hj]
    apply (c.emb_strictMono i).monotone
    change j.val ≤ c.partSize i - 1
    omega
  · exact le_max' _ _ ((mem_orderedBlock c i _).mpr ⟨_,rfl⟩)

/-- Unordered blocks determine an ordered partition, since both the entries
inside each block and the maxima of the blocks are strictly increasing. -/
theorem orderedParts_injective :
    Function.Injective (fun c : OrderedFinpartition n => univ.image (orderedBlock c)) := by
  intro c c' h
  have hl : c.length = c'.length := by
    have hh := congrArg card h
    rw [card_image_of_injective _ (orderedBlock_injective c),
      card_image_of_injective _ (orderedBlock_injective c')] at hh
    simpa using hh
  rcases c with ⟨len,size,hsize,emb,hemb,hmax,hdis,hcov⟩
  rcases c' with ⟨len',size',hsize',emb',hemb',hmax',hdis',hcov'⟩
  dsimp at hl
  subst len'
  let c : OrderedFinpartition n := ⟨len,size,hsize,emb,hemb,hmax,hdis,hcov⟩
  let c' : OrderedFinpartition n := ⟨len,size',hsize',emb',hemb',hmax',hdis',hcov'⟩
  change univ.image (orderedBlock c) = univ.image (orderedBlock c') at h
  have hr : Set.range (fun i => (orderedBlock c i).max' (orderedBlock_nonempty c i)) =
      Set.range (fun i => (orderedBlock c' i).max' (orderedBlock_nonempty c' i)) := by
    ext x
    constructor <;> rintro ⟨i, rfl⟩
    · obtain ⟨j,_,hj⟩ := mem_image.mp (h ▸ mem_image_of_mem (orderedBlock c) (mem_univ i))
      exact ⟨j, by simp only [hj]⟩
    · obtain ⟨j,_,hj⟩ := mem_image.mp
        (h.symm ▸ mem_image_of_mem (orderedBlock c') (mem_univ i))
      exact ⟨j, by simp only [hj]⟩
  have hmaxeq := (StrictMono.range_inj_of_wellFoundedLT
    (show StrictMono (fun i => (orderedBlock c i).max' (orderedBlock_nonempty c i)) by
      simpa only [orderedBlock_max] using c.parts_strictMono)
    (show StrictMono (fun i => (orderedBlock c' i).max' (orderedBlock_nonempty c' i)) by
      simpa only [orderedBlock_max] using c'.parts_strictMono)).mp hr
  have hb (i : Fin len) : orderedBlock c i = orderedBlock c' i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (h ▸ mem_image_of_mem (orderedBlock c) (mem_univ i))
    have hj' : j = i := c'.parts_strictMono.injective (by
      rw [← orderedBlock_max, ← orderedBlock_max]
      exact (show (orderedBlock c' j).max' _ = (orderedBlock c i).max' _ by
        simp only [hj]).trans (congrFun hmaxeq i))
    exact hj' ▸ hj.symm
  have hsz : size = size' := by
    funext i
    exact (orderedBlock_card c i).symm.trans ((congrArg card (hb i)).trans
      (orderedBlock_card c' i))
  subst size'
  have hembEq : emb = emb' := by
    funext i
    apply (StrictMono.range_inj_of_wellFoundedLT (hemb i) (hemb' i)).mp
    ext j
    exact (mem_orderedBlock c i j).symm.trans ((Iff.of_eq (congrArg (j ∈ ·) (hb i))).trans
      (mem_orderedBlock c' i j))
  subst emb'
  rfl

end

end SigmaModel.EuclidRecursion
