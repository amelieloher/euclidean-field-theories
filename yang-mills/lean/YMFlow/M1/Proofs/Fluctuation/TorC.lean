module

public import YMFlow.M1.Proofs.Fluctuation.TorB
public import YMFlow.Lib.Misc.Misc03

/-!
# Counting the points of a box which a translation moves out (helper of Fluctuation)

`#{x ∈ [0,M)⁴ : x + w ∉ [0,M)⁴} ≤ |w|₁ M³`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem card_out1 (M : ℕ) (w : ℤ) :
    ((Finset.Ico (0 : ℤ) M).filter fun t => ¬ (0 ≤ t + w ∧ t + w < M)).card ≤ w.natAbs := by
  have hsub : ((Finset.Ico (0 : ℤ) M).filter fun t => ¬ (0 ≤ t + w ∧ t + w < M)) ⊆
      Finset.Ico ((M : ℤ) - w) M ∪ Finset.Ico 0 (-w) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    simp only [Finset.mem_union, Finset.mem_Ico]
    by_cases h : 0 ≤ t + w
    · left; exact ⟨by have : ¬ (t + w < M) := fun h' => ht.2 ⟨h, h'⟩; omega, ht.1.2⟩
    · right; omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Ico, Int.card_Ico]
  omega

theorem card_out_coord (M : ℕ) (w : Pt ℤ) (α : Dir) :
    ((Lib.Misc.boxN M).filter fun x => ¬ (0 ≤ x α + w α ∧ x α + w α < M)).card ≤
      (w α).natAbs * M ^ 3 := by
  classical
  set S := (Finset.Ico (0 : ℤ) M).filter fun t => ¬ (0 ≤ t + w α ∧ t + w α < M)
  have hsub : ((Lib.Misc.boxN M).filter fun x => ¬ (0 ≤ x α + w α ∧ x α + w α < M)) ⊆
      Fintype.piFinset (Function.update (fun _ : Dir => Finset.Ico (0 : ℤ) M) α S) := by
    intro x hx
    simp only [Finset.mem_filter, Lib.Misc.boxN, Fintype.mem_piFinset] at hx
    rw [Fintype.mem_piFinset]
    intro β
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self]
      exact Finset.mem_filter.2 ⟨hx.1 β, hx.2⟩
    · rw [Function.update_of_ne hβ]; exact hx.1 β
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have e : ∀ β, (Function.update (fun _ : Dir => Finset.Ico (0 : ℤ) M) α S β).card =
      Function.update (fun _ : Dir => M) α S.card β := fun β => by
    by_cases hβ : β = α
    · subst hβ; simp
    · simp [Function.update_of_ne hβ]
  simp only [e]
  rw [Finset.prod_update_of_mem (Finset.mem_univ α)]
  simp only [Finset.prod_const]
  have hc : (Finset.univ \ {α} : Finset Dir).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  rw [hc]
  exact Nat.mul_le_mul_right _ (card_out1 M (w α))

theorem card_out (M : ℕ) (w : Pt ℤ) :
    ((Lib.Misc.boxN M).filter fun x => x + w ∉ Lib.Misc.boxN M).card ≤ (∑ α, (w α).natAbs) * M ^ 3 := by
  classical
  have hsub : ((Lib.Misc.boxN M).filter fun x => x + w ∉ Lib.Misc.boxN M) ⊆ Finset.univ.biUnion fun α =>
      (Lib.Misc.boxN M).filter fun x => ¬ (0 ≤ x α + w α ∧ x α + w α < M) := by
    intro x hx
    simp only [Finset.mem_filter, Lib.Misc.mem_boxN] at hx
    push Not at hx
    obtain ⟨hx1, α, hα⟩ := hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Lib.Misc.mem_boxN]
    refine ⟨α, hx1, fun h => ?_⟩
    have := hα (by simpa using h.1)
    simp at this
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun α _ => card_out_coord M w α

end YMFlow.M1.Fluctuation
