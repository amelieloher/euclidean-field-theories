module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Moves.Retest.IntervalCount
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # CompactRetestCount (P2:L1535, L1762–1767)

Assign each inter-attempt interval to a failure and count those failures by touched blocks.
-/

public section

namespace SigmaModel
namespace CompactRetestCount

open Compact

private theorem length_filter_failure_le {X Y B J : Type*} [DecidableEq B] [DecidableEq J]
    {block : X → B} {obs : Y → B} {n : ℕ} (rules : J → MoveRule X Y B block obs n)
    (word : List (Attempt rules)) (labels : Finset J)
    (hne : ∀ j ∈ labels, (rules j).moving.Nonempty) :
    (word.filter fun a => failureAt a && decide (a.1 ∈ labels)).length ≤
      ∑ j ∈ labels, ∑ o ∈ (rules j).moving, (word.filter (touches o)).length := by
  let q (a : Attempt rules) := failureAt a && decide (a.1 ∈ labels)
  let positions (o : B) :=
    Finset.univ.filter fun i : Fin word.length => touches o (word.get i) = true
  let atLabel (j : J) := (rules j).moving.biUnion positions
  let failures := Finset.univ.filter fun i : Fin word.length => q (word.get i) = true
  have hcover : failures ⊆ labels.biUnion atLabel := by
    intro i hi
    have hq := (Finset.mem_filter.mp hi).2
    simp only [q, Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨o, ho⟩ := hne _ hq.2
    apply Finset.mem_biUnion.mpr
    refine ⟨(word.get i).1, hq.2, Finset.mem_biUnion.mpr ⟨o, ho, ?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [touches, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hq.1, ho⟩
  calc
    (word.filter q).length = failures.card := (card_filter_positions word q).symm
    _ ≤ (labels.biUnion atLabel).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ labels, (atLabel j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ labels, ∑ o ∈ (rules j).moving, (word.filter (touches o)).length := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [atLabel, positions, card_filter_positions] using
        (Finset.card_biUnion_le (s := (rules j).moving) (t := positions))

theorem proof : CompactRetestCount.Stmt := by
  intro X Y B J _ _ _ block obs n rules word hne hreset j
  let neighbours := Finset.univ.filter fun k =>
    k = j ∨ (rules k).patch ∩ (rules j).patch ≠ ∅
  let p (a : Attempt rules) := decide (a.1 = j)
  let q (a : Attempt rules) := failureAt a && decide (a.1 ∈ neighbours)
  have hsep (i i' : Fin word.length) (hlt : i < i')
      (hi : p (word.get i) = true) (hi' : p (word.get i') = true) :
      ∃ h : Fin word.length, i ≤ h ∧ h < i' ∧ q (word.get h) = true := by
    have hiLabel : (word.get i).1 = j := of_decide_eq_true hi
    have hi'Label : (word.get i').1 = j := of_decide_eq_true hi'
    obtain ⟨h, hih, hhi, hf, hn⟩ := hreset i i' hlt (hiLabel.trans hi'Label.symm)
    refine ⟨h, hih, hhi, ?_⟩
    simp only [q, Bool.and_eq_true, decide_eq_true_eq, neighbours, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨hf, ?_⟩
    change (word.get h).1 = (word.get i).1 ∨ adjacent rules (word.get h).1 (word.get i).1 at hn
    simpa only [hiLabel, adjacent] using hn
  exact (length_filter_le_one_add_of_intervening word p q hsep).trans
    (Nat.add_le_add_left (length_filter_failure_le rules word neighbours (fun k _ => hne k)) 1)

end CompactRetestCount
end SigmaModel
