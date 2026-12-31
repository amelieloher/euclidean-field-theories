module

public import KPZ.Defs.Sec08

/-!
# Time sets for the cuts

The retained intervals of Section 8.5 agree almost everywhere with the
active interval after the removals of the proof of Lemma 8.7.
-/

open Filter MeasureTheory Set

namespace KPZ.CutsProof

variable {k : ℕ} (r : Fin (k + 2) → ℝ)

@[expose] public noncomputable def pieceTimes (j : Fin (k + 1)) : Set ℝ :=
  Icc (r j.castSucc + 1) (r j.succ - 1)

@[expose] public noncomputable def retainedTimes : Set ℝ := ⋃ j, pieceTimes r j

@[expose] public noncomputable def activeTimes : Set ℝ :=
  Icc (r 0 + 1) (r (Fin.last (k + 1)) - 1)

@[expose] public noncomputable def removedTimes : Set ℝ := activeTimes r \ retainedTimes r

public theorem strictMono_times (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) :
    StrictMono r := Fin.strictMono_iff_lt_succ.2 fun j => by linarith [hr j]

public theorem pieceTimes_subset (hr : Monotone r) (j : Fin (k + 1)) :
    pieceTimes r j ⊆ activeTimes r :=
  Icc_subset_Icc (add_le_add_left (hr (Fin.zero_le _)) 1)
    (sub_le_sub_right (hr (Fin.le_last _)) 1)

public theorem pieceTimes_subset_piece (j : Fin (k + 1)) :
    pieceTimes r j ⊆ Icc (r j.castSucc) (r j.succ) := by
  apply Icc_subset_Icc <;> linarith

public theorem pairwise_pieceTimes (hr : Monotone r) :
    Pairwise fun i j => Disjoint (pieceTimes r i) (pieceTimes r j) := by
  have h (i j : Fin (k + 1)) (hij : i < j) : Disjoint (pieceTimes r i) (pieceTimes r j) := by
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    have hle : r i.succ ≤ r j.castSucc := hr (show i.succ ≤ j.castSucc from hij)
    change r i.castSucc + 1 ≤ w ∧ w ≤ r i.succ - 1 at hw
    change r j.castSucc + 1 ≤ w ∧ w ≤ r j.succ - 1 at hw'
    linarith [hw.2, hw'.1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · exact (h j i hgt).symm

public theorem retainedTimes_subset (hr : Monotone r) : retainedTimes r ⊆ activeTimes r :=
  iUnion_subset fun j => pieceTimes_subset r hr j

public theorem activeTimes_subset : activeTimes r ⊆ Icc (r 0) (r (Fin.last (k + 1))) := by
  apply Icc_subset_Icc <;> linarith

public theorem activeTimes_eq_union (hr : Monotone r) :
    activeTimes r = retainedTimes r ∪ removedTimes r :=
  (union_sdiff_cancel (retainedTimes_subset r hr)).symm

public theorem measurable_retainedTimes : MeasurableSet (retainedTimes r) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

public theorem measurable_removedTimes : MeasurableSet (removedTimes r) :=
  measurableSet_Icc.diff (measurable_retainedTimes r)

/-- Each point between the endpoints lies between some consecutive times. -/
private theorem mem_piece_interval {w : ℝ} (hw₁ : r 0 ≤ w)
    (hw₂ : w < r (Fin.last (k + 1))) :
    ∃ j : Fin (k + 1), w ∈ Ico (r j.castSucc) (r j.succ) := by
  classical
  let F := Finset.univ.filter fun i => w < r i
  have hF : F.Nonempty := ⟨Fin.last (k + 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hw₂⟩⟩
  let i := F.min' hF
  have hi : w < r i := (Finset.mem_filter.1 (Finset.min'_mem F hF)).2
  have hi₀ : i ≠ 0 := fun h => (not_lt_of_ge hw₁) (h ▸ hi)
  let j := i.pred hi₀
  have he : j.succ = i := Fin.succ_pred i hi₀
  refine ⟨j, ?_, he ▸ hi⟩
  by_contra! h
  have hmin : i ≤ j.castSucc := Finset.min'_le F j.castSucc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [← he] at hmin
  exact (not_le_of_gt (Fin.castSucc_lt_succ (i := j))) hmin

private theorem ae_avoid_piece_ends :
    ∀ᵐ w ∂(volume : Measure ℝ), ∀ i : Fin k,
      w ≠ r i.castSucc.succ - 1 ∧ w ≠ r i.castSucc.succ + 1 := by
  rw [ae_all_iff]
  intro i
  exact (volume.ae_ne _).and (volume.ae_ne _)

public theorem retainedTimes_ae_eq_removal (hr : Monotone r) :
    retainedTimes r =ᵐ[(volume : Measure ℝ)]
      (activeTimes r \ ⋃ i : Fin k, Icc (r i.castSucc.succ - 1) (r i.castSucc.succ + 1)) := by
  filter_upwards [ae_avoid_piece_ends r] with w hw
  apply propext
  constructor
  · intro hm
    refine ⟨retainedTimes_subset r hr hm, ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    intro hn
    obtain ⟨i, hi⟩ := mem_iUnion.1 hn
    change r j.castSucc + 1 ≤ w ∧ w ≤ r j.succ - 1 at hj
    have hc : i.castSucc ≤ j ∨ j ≤ i.castSucc := le_total _ _
    rcases hc with hle | hle
    · by_cases he : j ≤ i.castSucc
      · have hjeq := le_antisymm he hle
        subst j
        exact (hw i).1 (le_antisymm hj.2 hi.1)
      · have ht : r i.castSucc.succ ≤ r j.castSucc := hr (show i.castSucc.succ ≤ j.castSucc from
          lt_of_not_ge he)
        have hwl : r i.castSucc.succ + 1 ≤ w := (add_le_add_left ht 1).trans hj.1
        exact (hw i).2 (le_antisymm hi.2 hwl)
    · have ht : r j.succ ≤ r i.castSucc.succ := hr (Fin.succ_le_succ_iff.2 hle)
      have hwu : w ≤ r i.castSucc.succ - 1 := hj.2.trans (sub_le_sub_right ht 1)
      exact (hw i).1 (le_antisymm hwu hi.1)
  · rintro ⟨hm, hn⟩
    have hfirst : r 0 ≤ w := by linarith [hm.1]
    have hlast : w < r (Fin.last (k + 1)) := by linarith [hm.2]
    obtain ⟨j, hj⟩ := mem_piece_interval r hfirst hlast
    apply mem_iUnion.2
    refine ⟨j, ?_, ?_⟩
    · revert hj
      refine Fin.cases (fun _ => hm.1) (fun i hi => ?_) j
      by_contra! h
      exact hn (mem_iUnion.2 ⟨i, by
        rw [← Fin.castSucc_succ]
        exact ⟨by linarith [hi.1], h.le⟩⟩)
    · revert hj
      refine Fin.lastCases (fun _ => hm.2) (fun i hi => ?_) j
      by_contra! h
      exact hn (mem_iUnion.2 ⟨i, ⟨h.le, by linarith [hi.2]⟩⟩)

end KPZ.CutsProof
