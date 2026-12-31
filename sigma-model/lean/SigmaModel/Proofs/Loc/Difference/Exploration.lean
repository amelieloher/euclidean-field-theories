module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# LocRegionDifference, weighted exploration (L2958)

A partially exposed component determines the next set of choices. A completed
component has no extension, and each extension belongs to one next choice.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators Classical

theorem exploration_sum_le_one {V : Type} [Fintype V]
    (F : Finset (Finset V)) (w : V → ℝ) (next : Finset V → Finset V)
    (hw : ∀ v, 0 ≤ w v) (hbudget : ∀ P, ∑ v ∈ next P, w v ≤ 1)
    (hnew : ∀ P, Disjoint (next P) P)
    (hdone : ∀ P ∈ F, next P = ∅)
    (hstep : ∀ W ∈ F, ∀ P ⊆ W, P ≠ W → ∃! v, v ∈ next P ∧ v ∈ W) :
    ∑ W ∈ F, ∏ v ∈ W, w v ≤ 1 := by
  have bound (P : Finset V) :
      ∑ W ∈ F.filter (P ⊆ ·), ∏ v ∈ W \ P, w v ≤ 1 := by
    induction hcardP : Fintype.card V - P.card using Nat.strong_induction_on generalizing P with
    | h k ih =>
      by_cases hP : P ∈ F
      · have he : F.filter (P ⊆ ·) = {P} := by
          ext W
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hW, hPW⟩
            by_contra hWP
            obtain ⟨v, hv, _⟩ := hstep W hW P hPW (Ne.symm hWP)
            simpa [hdone P hP] using hv.1
          · rintro rfl
            exact ⟨hP, subset_refl _⟩
        simp [he]
      · let Ext := F.filter (P ⊆ ·)
        have split_sum :
            (∑ W ∈ Ext, ∏ v ∈ W \ P, w v) =
              ∑ v ∈ next P, w v * ∑ W ∈ F.filter (insert v P ⊆ ·),
                ∏ u ∈ W \ insert v P, w u := by
          have split_one (v : V) (hv : v ∈ next P) :
              w v * (∑ W ∈ F.filter (insert v P ⊆ ·), ∏ u ∈ W \ insert v P, w u) =
                ∑ W ∈ Ext, if v ∈ W then ∏ u ∈ W \ P, w u else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have he : Ext.filter (v ∈ ·) = F.filter (insert v P ⊆ ·) := by
              ext W
              simp only [Ext, Finset.mem_filter, Finset.insert_subset_iff]
              tauto
            rw [he]
            refine Finset.sum_congr rfl fun W hW => ?_
            have hvW := (Finset.insert_subset_iff.mp (Finset.mem_filter.mp hW).2).1
            have hvP := fun hp => Finset.disjoint_left.mp (hnew P) hv hp
            have hvWP := Finset.mem_sdiff.mpr ⟨hvW, hvP⟩
            rw [← Finset.prod_erase_mul _ _ hvWP, mul_comm (w v),
              Finset.sdiff_insert]
          rw [Finset.sum_congr rfl split_one, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun W hW => ?_)
          obtain ⟨hW, hPW⟩ := Finset.mem_filter.mp hW
          obtain ⟨v, hv, huniq⟩ := hstep W hW P hPW fun h => hP (h ▸ hW)
          rw [Finset.sum_eq_single_of_mem v hv.1]
          · simp [hv.2]
          · exact fun u hu huv => ite_eq_right (fun h => huv (huniq u ⟨hu, h⟩))
        rw [split_sum]
        refine (Finset.sum_le_sum (g := w) fun v hv => ?_).trans (hbudget P)
        have hvP := fun hp => Finset.disjoint_left.mp (hnew P) hv hp
        have hc : Fintype.card V - (insert v P).card < k := by
          have hcard := Finset.card_le_univ (insert v P)
          rw [Finset.card_insert_of_notMem hvP] at hcard ⊢
          omega
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ih _ hc _ rfl) (hw v)
  simpa using bound ∅

end SigmaModel.LocRegionDifference
