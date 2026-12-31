module

public import SigmaModel.Statements.Bg.Gauss2.Wick

/-!
# Weighted pairings

The labelled pairing sums in Wick's formula at L1930–L1932, L2050 and L2548.
-/

public section

open Finset Classical

namespace SigmaModel.Bg.WickPairings

noncomputable section

variable {ι : Type*} [DecidableEq ι]

theorem pair_card {i j : ι} (h : i ≠ j) : ({i, j} : Finset ι).card = 2 :=
  card_eq_two.mpr ⟨i, j, h, rfl⟩

theorem even_card {s : Finset ι} {P : Finpartition s} (h : IsPairing P) :
    s.card = 2 * P.parts.card := by
  rw [← P.sum_card_parts, sum_congr rfl h, sum_const, Nat.mul_comm]
  simp

private theorem sup_erase_part {s b : Finset ι} (P : Finpartition s) (hb : b ∈ P.parts) :
    (P.parts.erase b).sup id = s \ b := by
  ext i
  simp only [mem_sup, mem_erase, mem_sdiff, id_eq]
  constructor
  · rintro ⟨c, ⟨hcb, hc⟩, hi⟩
    exact ⟨P.subset hc hi, fun hib => hcb (P.eq_of_mem_parts hc hb hi hib)⟩
  · rintro ⟨hi, hib⟩
    obtain ⟨c, hc, hic⟩ := P.exists_mem hi
    exact ⟨c, ⟨fun h => hib (h ▸ hic), hc⟩, hic⟩

private def removePart {s b : Finset ι} (P : Finpartition s) (hb : b ∈ P.parts) :
    Finpartition (s \ b) :=
  P.ofSubset (erase_subset _ _) (sup_erase_part P hb)

private def addPart {s b : Finset ι} (hb : b ⊆ s) (hn : b.Nonempty)
    (P : Finpartition (s \ b)) : Finpartition s :=
  P.extend hn.ne_empty disjoint_sdiff.symm (sdiff_union_of_subset hb)

private theorem part_notMem_rest {s b : Finset ι} (hn : b.Nonempty)
    (P : Finpartition (s \ b)) : b ∉ P.parts := by
  obtain ⟨i, hi⟩ := hn
  exact fun hb => (mem_sdiff.mp (P.subset hb hi)).2 hi

/-- The sum over labelled pairings, with an arbitrary weight for each block. -/
@[expose] def sumWeights {R : Type*} [CommSemiring R] (w : Finset ι → R) (s : Finset ι) : R :=
  ∑ P ∈ (univ : Finset (Finpartition s)).filter IsPairing, ∏ b ∈ P.parts, w b

@[simp]
theorem sumWeights_empty {R : Type*} [CommSemiring R] (w : Finset ι → R) :
    sumWeights w ∅ = 1 := by
  have hs (P : Finpartition (∅ : Finset ι)) : P.parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  have hp (P : Finpartition (∅ : Finset ι)) : IsPairing P := by
    simp [IsPairing, hs]
  let : Unique (Finpartition (∅ : Finset ι)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset ι)))
  simp [sumWeights, hp, hs]

private theorem sum_with_part {R : Type*} [CommSemiring R] (w : Finset ι → R)
    {s b : Finset ι} (hb : b ⊆ s) (hc : b.card = 2) :
    ∑ P ∈ ((univ : Finset (Finpartition s)).filter IsPairing).filter (fun P => b ∈ P.parts),
       ∏ c ∈ P.parts, w c = w b * sumWeights w (s \ b) := by
  classical
  have hn : b.Nonempty := card_pos.mp (by omega)
  simp only [sumWeights, mul_sum]
  refine sum_bij' (fun P hP => removePart P (mem_filter.mp hP).2)
    (fun P _ => addPart hb hn P) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    simp only [mem_filter, mem_univ, true_and] at hP ⊢
    exact fun c hc' => hP.1 c (mem_of_mem_erase hc')
  · intro P hP
    simp only [mem_filter, mem_univ, true_and] at hP ⊢
    refine ⟨fun c hc' => ?_, mem_insert_self _ _⟩
    rcases mem_insert.mp hc' with rfl | h
    · exact hc
    · exact hP c h
  · intro P hP
    apply Finpartition.ext
    exact insert_erase (mem_filter.mp hP).2
  · intro P _
    apply Finpartition.ext
    exact erase_insert (part_notMem_rest hn P)
  · intro P hP
    exact (mul_prod_erase _ _ (mem_filter.mp hP).2).symm

theorem sumWeights_step {R : Type*} [CommSemiring R] (w : Finset ι → R)
    {s : Finset ι} {i : ι} (hi : i ∈ s) :
    sumWeights w s = ∑ j ∈ s.erase i, w {i, j} * sumWeights w (s \ {i, j}) := by
  classical
  let T := (univ : Finset (Finpartition s)).filter IsPairing
  let f : ι → Finset ι := fun j => {i, j}
  have hm (P : Finpartition s) (hP : P ∈ T) : P.part i ∈ (s.erase i).image f := by
    have hp := P.part_mem.mpr hi
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp ((mem_filter.mp hP).2 _ hp)
    have h : i = a ∨ i = b := by simpa [he] using P.mem_part hi
    rcases h with rfl | rfl
    · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, P.subset hp (by simp [he])⟩,
        he.symm⟩
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, P.subset hp (by simp [he])⟩,
        by simpa [f, pair_comm] using he.symm⟩
  change (∑ P ∈ T, ∏ b ∈ P.parts, w b) = _
  rw [← sum_fiberwise_of_maps_to hm, sum_image]
  · refine sum_congr rfl fun j hj => ?_
    have he : T.filter (fun P => P.part i = f j) = T.filter (fun P => f j ∈ P.parts) := by
      ext P
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨fun h => h ▸ P.part_mem.mpr hi,
        fun h => P.part_eq_of_mem h (by simp [f])⟩
    rw [he]
    exact sum_with_part w (by simp [f, insert_subset_iff, hi, mem_of_mem_erase hj])
      (pair_card (ne_of_mem_erase hj).symm)
  · intro j hj k hk he
    have : j ∈ f k := he ▸ (by simp [f] : j ∈ f j)
    exact mem_singleton.mp ((mem_insert.mp this).resolve_left (ne_of_mem_erase hj))

end

end SigmaModel.Bg.WickPairings
