module

public import SigmaModel.Proofs.Hist.JetLocalisation.DeleteOutside
public import SigmaModel.Proofs.Hist.JetLocalisation.Separation
public import SigmaModel.Proofs.Hist.JetLocalisation.AgreementData

/-! Off the long-coverage event, deleting histories preserves the short insertion domain,
P2:L2258–2260. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath M : ℝ} {P s : ℕ} {I : Fin m → X ⊕ Y}
  {E : Set d.Word} {r : State X Y n} {γ : d.Collection}

omit [DecidableEq X] [DecidableEq Y] in
theorem undo_agree_of_slotMoves (hp : RuleProperties d C P c₀ cPath)
    {γ η : d.Collection} {A : Finset (Site R R)} {r r' : State X Y n}
    (hr : d.Agree A r r')
    (h : ∀ o ∈ A, ∀ j, slotMoves d o (γ j) = slotMoves d o (η j)) :
    d.Agree A (Collection.undo γ r) (Collection.undo η r') := by
  intro z hz
  let o := d.blockOf z
  have h₁ := undoList_filter hp.blockMap hp.locality o (moves d γ)
    (r := r) (r' := r') (fun w hw => hr w (hw ▸ hz)) z rfl
  have h₂ := undoList_filter hp.blockMap hp.locality o (moves d η)
    (r := r') (r' := r') (fun _ _ => rfl) z rfl
  rw [filter_moves_eq_slots, congrArg (List.flatMap · _) (funext (h o hz)),
    ← filter_moves_eq_slots] at h₁
  rw [undo_eq, undo_eq]
  exact h₁.trans h₂.symm

omit [DecidableEq X] [DecidableEq Y] in
theorem insertionAllowed_short_deletion (hp : RuleProperties d C P c₀ cPath)
    (hM : SizeBound d M) (hγ : d.active E r γ)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s, γ ∉ hasLongAt d M s o)
    {S : Finset (Finset (Fin m))} (hS : ∀ K ∈ S, K.Nonempty) (g : S → d.Word) :
    insertionAllowed d g E (shortHistory d M s) r I γ ↔
      insertionAllowed d g E (shortHistory d M s) r I (shortCollection d E r M s I γ) := by
  constructor
  · rintro ⟨h, hpair⟩
    refine ⟨fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1, (h j).2.2.2.1,
      (h j).2.2.2.2.1, fun a ha => ?_⟩, hpair⟩
    obtain ⟨k, hk⟩ := HistoryInsertionSmallness.mem_memberList.mp ha
    exact (h j).2.2.2.2.2 _ (HistoryInsertionSmallness.mem_memberList.mpr
      ⟨k, (shortCollection_eq_inr hk).1⟩)
  · intro hg
    refine ⟨fun j => ⟨(hg.1 j).1, (hg.1 j).2.1, (hg.1 j).2.2.1, (hg.1 j).2.2.2.1,
      (hg.1 j).2.2.2.2.1, fun a ha => ?_⟩, hg.2⟩
    by_cases hmeet : (a.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty
    · have hm := hmeet
      obtain ⟨o, ho⟩ := hm
      have ho' := Finset.mem_inter.mp ho
      have hshort : a ∈ shortHistory d M s := by
        change 8 * M * (a.1.count : ℝ) ≤ s
        exact le_of_not_gt fun h => hno o ho'.2 ⟨a, ha, ho'.1, h⟩
      obtain ⟨k, hk⟩ := HistoryInsertionSmallness.mem_memberList.mp ha
      refine (hg.1 j).2.2.2.2.2 _ (HistoryInsertionSmallness.mem_memberList.mpr
        ⟨k, shortCollection_of_inr hk ⟨(hγ.2.2 a ha).1, hshort, (hγ.2.2 a ha).2, hmeet⟩⟩)
    · apply compatible_of_sites_disjoint hp
      rw [Finset.disjoint_left]
      intro o ho ho'
      have hob := neighbourhood_mono_radius (show s / 8 ≤ s by omega)
        (insertedSites hM hS g hg j ho)
      exact hmeet ⟨o, Finset.mem_inter.mpr ⟨ho', hob⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem jetLoad_short_eq (hp : RuleProperties d C P c₀ cPath)
    (hγ : d.active E r γ)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s, γ ∉ hasLongAt d M s o) :
    jetLoad I (shortCollection d E r M s I γ) = jetLoad I γ := by
  classical
  unfold jetLoad
  refine Finset.sum_congr rfl fun o ho => ?_
  have ho' : o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, o, ho, by simp [siteDist]⟩
  unfold HistoryInsertionSmallness.load
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold shortCollection
  cases he : γ j with
  | inl u => rfl
  | inr g =>
    dsimp only
    by_cases hm : o ∈ g.moving
    · have hx := moving_subset_sites hp.locality g (hγ.2.1.1 j g he).1 hm
      have hg := HistoryInsertionSmallness.mem_memberList.mpr ⟨j, he⟩
      have hs : g ∈ shortHistory d M s := by
        change 8 * M * (g.1.count : ℝ) ≤ s
        exact le_of_not_gt fun h => hno o ho' ⟨g, hg, hx, h⟩
      rw [ite_eq_left ⟨(hγ.2.2 g hg).1, hs, (hγ.2.2 g hg).2,
        ⟨o, Finset.mem_inter.mpr ⟨hx, ho'⟩⟩⟩]
    · split_ifs
      · rfl
      · simp [hm]

end SigmaModel.HistoryJetLocalisation

