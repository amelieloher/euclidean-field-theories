module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.FinRange

/-! Counting distinct intervals for CompactRetestCount (P2:L1535, L1762–1767). -/

public section

namespace SigmaModel.CompactRetestCount

/-- Filtering list positions counts all occurrences passing the test, including duplicates. -/
theorem card_filter_positions {α : Type*} (word : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin word.length => p (word.get i) = true).card =
      (word.filter p).length := by
  rw [← List.toFinset_finRange, ← List.toFinset_filter,
    List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    ← List.countP_eq_length_filter]
  change List.countP (p ∘ word.get) (List.finRange word.length) = _
  rw [← List.countP_map, ← List.ofFn_eq_map, List.ofFn_get, List.countP_eq_length_filter]

private theorem countP_take_strict {α : Type*} (word : List α) (q : α → Bool)
    {i h j : Fin word.length} (hi : i ≤ h) (hj : h < j)
    (hq : q (word.get h) = true) :
    (word.take i.val).countP q < (word.take j.val).countP q := by
  have hleft : (word.take i.val).countP q ≤ (word.take h.val).countP q :=
    (List.take_sublist_take_left hi).countP_le
  have hright : (word.take (h.val + 1)).countP q ≤ (word.take j.val).countP q :=
    (List.take_sublist_take_left (Nat.succ_le_of_lt hj)).countP_le
  have hstep : (word.take (h.val + 1)).countP q = (word.take h.val).countP q + 1 := by
    rw [List.take_succ_eq_append_getElem h.isLt, List.countP_append, List.countP_singleton]
    simp [← List.get_eq_getElem, hq]
  omega

/-- Separated occurrences of `p` number at most one more than occurrences of `q`.
The witness of separation can be the earlier occurrence of `p`. -/
theorem length_filter_le_one_add_of_intervening {α : Type*} (word : List α)
    (p q : α → Bool)
    (hsep : ∀ i j : Fin word.length, i < j → p (word.get i) = true →
      p (word.get j) = true →
      ∃ h : Fin word.length, i ≤ h ∧ h < j ∧ q (word.get h) = true) :
    (word.filter p).length ≤ 1 + (word.filter q).length := by
  let rank (i : Fin word.length) := (word.take i.val).countP q
  let positions := Finset.univ.filter fun i : Fin word.length => p (word.get i) = true
  have hlt {i j : Fin word.length} (hi : i ∈ positions) (hj : j ∈ positions) (hij : i < j) :
      rank i < rank j := by
    obtain ⟨h, hih, hhj, hq⟩ := hsep i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact countP_take_strict word q hih hhj hq
  have hcard : positions.card ≤ (Finset.range (word.countP q + 1)).card := by
    apply Finset.card_le_card_of_injOn rank
    · intro i _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (List.take_sublist i.val word).countP_le)
    · intro i hi j hj he
      rcases lt_trichotomy i j with hij | hij | hji
      · exact (ne_of_lt (hlt hi hj hij) he).elim
      · exact hij
      · exact (ne_of_gt (hlt hj hi hji) he).elim
  simpa only [positions, card_filter_positions, Finset.card_range, List.countP_eq_length_filter,
    Nat.add_comm] using hcard

end SigmaModel.CompactRetestCount
