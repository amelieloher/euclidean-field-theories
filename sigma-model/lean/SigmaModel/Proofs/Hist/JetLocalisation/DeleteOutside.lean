module

public import SigmaModel.Proofs.Hist.JetLocalisation.Guard
public import SigmaModel.Proofs.Hist.JetLocalisation.LongTail
public import SigmaModel.Proofs.Hist.Insertion.Moves
public import SigmaModel.Proofs.Hist.Insertion.Collections
import SigmaModel.Proofs.Hist.BirthRates.Words

/-! Deleting histories outside the neighbourhood does not change the local inverse moves,
P2:L2258–2262. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

@[expose] def slotMoves (d : StepData X Y (Site R R) J n) (o : Site R R) :
    Unit ⊕ d.Word → List (Attempt d.rules) :=
  Sum.elim (fun _ => []) (fun g => g.attempts.reverse.filter (keep d o))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem filter_moves_eq_slots (γ : d.Collection) (o : Site R R) :
    ((moves d γ).filter (keep d o)) = (Finset.univ : Finset J).sort.flatMap
      (fun j => slotMoves d o (γ j)) := by
  unfold moves
  rw [HistoryJetInsertion.memberList_eq_filterMap, List.filter_flatMap]
  generalize (Finset.univ : Finset J).sort = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    cases h : γ j
    · simpa only [h, List.flatMap_cons, List.filterMap_cons, Sum.getRight?_inl, slotMoves,
        Sum.elim_inl, List.nil_append] using ih
    · simp only [h, List.flatMap_cons, List.filterMap_cons, Sum.getRight?_inr]
      rw [ih]
      rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem slotMoves_eq_nil {g : d.Word} (hg : g.Valid)
    (o : Site R R) (ho : o ∉ g.moving) :
    slotMoves d o (Sum.inr g) = [] := by
  unfold slotMoves
  simp only [Sum.elim_inr, List.filter_eq_nil_iff]
  intro a ha
  rw [List.mem_reverse] at ha
  cases h : keep d o a
  · decide
  · have hk := h
    rw [keep, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact (ho (Finset.mem_biUnion.mpr
      ⟨a.1, HistoryBirthRates.fail_label hg a ha hk.1, hk.2⟩)).elim

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem insertMany_slotMoves_congr {S : Finset (Finset (Fin m))} (g : S → d.Word)
    (o : Site R R) {γ η : d.Collection}
    (h : ∀ j, slotMoves d o (γ j) = slotMoves d o (η j)) :
    ∀ j, slotMoves d o (insertMany d g γ j) = slotMoves d o (insertMany d g η j) := by
  classical
  unfold insertMany
  generalize S.attach.toList = l
  induction l generalizing γ η with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro j
    unfold Collection.insert
    split_ifs with hi
    · by_cases hj : j = (g i).1.failures.min' hi
      · subst j
        simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact h j
    · exact h j

omit [DecidableEq X] [DecidableEq Y] in
/-- Away from the long-coverage event, truncation changes no move within the observed region. -/
theorem shortCollection_slotMoves {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) {E : Set d.Word} {r : State X Y n}
    {M : ℝ} {s : ℕ} {I : Fin m → X ⊕ Y}
    {γ : d.Collection} (hγ : d.active E r γ) {o : Site R R}
    (ho : o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s)
    (hno : γ ∉ hasLongAt d M s o) :
    ∀ j, slotMoves d o (shortCollection d E r M s I γ j) = slotMoves d o (γ j) := by
  classical
  intro j
  unfold shortCollection
  cases he : γ j with
  | inl u => rfl
  | inr g =>
    have hg := (hγ.2.1.1 j g he).1
    have hmem := HistoryInsertionSmallness.mem_memberList.mpr ⟨j, he⟩
    by_cases hm : o ∈ g.moving
    · have hx := moving_subset_sites hp.locality g hg hm
      have hshort : g ∈ shortHistory d M s := by
        change 8 * M * (g.1.count : ℝ) ≤ s
        apply le_of_not_gt
        intro hn
        exact hno ⟨g, hmem, hx, hn⟩
      dsimp only
      rw [ite_eq_left ⟨(hγ.2.2 g hmem).1, hshort, (hγ.2.2 g hmem).2,
        ⟨o, Finset.mem_inter.mpr ⟨hx, ho⟩⟩⟩]
    · dsimp only
      split_ifs
      · rfl
      · exact (slotMoves_eq_nil hg.1 o hm).symm

end SigmaModel.HistoryJetLocalisation


