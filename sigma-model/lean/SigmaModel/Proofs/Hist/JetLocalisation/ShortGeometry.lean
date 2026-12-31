module

public import SigmaModel.Proofs.Hist.JetLocalisation.Bounds
public import SigmaModel.Proofs.Hist.JetLocalisation.Increments

/-! Geometry and load of the short insertion domain, P2:L2243–2249 and P2:L2258–2264. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath M : ℝ} {P s : ℕ} {E : Set d.Word} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {γ : d.Collection}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A short history meeting a labelled site lies within distance `s / 8` of the labels. -/
theorem shortSites_of_label (hM : SizeBound d M) {g : d.Word} (hg : g.IsHistory d.cap)
    (hshort : g ∈ shortHistory d M s) {A : Finset (Site R R)}
    (hmeet : (g.sites ∩ A).Nonempty) :
    g.sites ⊆ Compact.neighbourhood A (s / 8) := by
  have hs : 8 * M * (g.1.count : ℝ) ≤ s := hshort
  have hsize := hM g hg
  have hdiam : 8 * setDiameter g.sites ≤ s := by
    have h : 8 * (setDiameter g.sites : ℝ) ≤ s := by
      push_cast at hsize
      linarith [Nat.cast_nonneg (α := ℝ) g.sites.card]
    exact_mod_cast h
  obtain ⟨y, hy⟩ := hmeet
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  intro x hx
  have hxy : siteDist x y ≤ setDiameter g.sites :=
    (Finset.le_sup (f := fun y => siteDist x y) hy₁).trans
      (Finset.le_sup (f := fun x => g.sites.sup fun y => siteDist x y) hx)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy₂, by omega⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem insertedSites (hM : SizeBound d M) {S : Finset (Finset (Fin m))}
    (hS : ∀ K ∈ S, K.Nonempty) (g : S → d.Word)
    (hg : insertionAllowed d g E (shortHistory d M s) r I γ) (j : S) :
    (g j).sites ⊆ Compact.neighbourhood (jetSites d I Finset.univ) (s / 8) := by
  refine shortSites_of_label hM (hg.1 j).1 (hg.1 j).2.2.1 ?_
  obtain ⟨i, hi⟩ := hS _ j.2
  exact ⟨_, Finset.mem_inter.mpr
    ⟨(hg.1 j).2.2.2.2.1 (Finset.mem_image_of_mem _ hi),
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem insertedMoving (hp : RuleProperties d C P c₀ cPath) (hM : SizeBound d M)
    {S : Finset (Finset (Fin m))} (hS : ∀ K ∈ S, K.Nonempty) (g : S → d.Word)
    (hg : insertionAllowed d g E (shortHistory d M s) r I γ) (j : S) :
    (g j).moving ⊆ Compact.neighbourhood (jetSites d I Finset.univ) (s / 8) :=
  (moving_subset_sites hp.locality _ (hg.1 j).1).trans (insertedSites hM hS g hg j)

omit [DecidableEq X] [DecidableEq Y] in
theorem short_inserted_load (hp : RuleProperties d C P c₀ cPath) (hM : 0 < M) (hm : m ≤ 9)
    {S : Finset (Finset (Fin m))} (g : S → d.Word) (hγ : Collection.Valid d.cap γ)
    (hg : insertionAllowed d g E (shortHistory d M s) r I (shortCollection d E r M s I γ)) :
    (jetLoad I (insertMany d g (shortCollection d E r M s I γ)) : ℝ) ≤
      9 * ((s : ℝ) / (8 * M)) := by
  let η := shortCollection d E r M s I γ
  have hη : Collection.Valid d.cap η :=
    ⟨fun j g h => hγ.1 j g (shortCollection_eq_inr h).1,
      fun j k g h hjk hg hh => hγ.2 j k g h hjk (shortCollection_eq_inr hg).1
        (shortCollection_eq_inr hh).1⟩
  obtain ⟨hv, hm', _⟩ := insertMany_fixed hp g η hη hg Finset.univ (fun _ => Finset.subset_univ _)
  rw [jetLoad, Nat.cast_sum]
  calc
    _ ≤ ∑ _o ∈ jetBlocks d I, (s : ℝ) / (8 * M) := by
      refine Finset.sum_le_sum fun o _ => load_le_of_short hp hM _ hv o ?_
      intro a ha _
      rcases hm' a ha with ha | ⟨j, rfl⟩
      · obtain ⟨j, hj⟩ := HistoryInsertionSmallness.mem_memberList.mp ha
        exact (shortCollection_eq_inr hj).2.2.1
      · exact (hg.1 j).2.2.1
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_jetBlocks_le I).trans hm) (by positivity)

end SigmaModel.HistoryJetLocalisation
