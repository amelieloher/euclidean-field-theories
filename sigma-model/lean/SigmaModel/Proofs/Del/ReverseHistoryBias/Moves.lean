module

public import SigmaModel.Defs.Hist.Deletion
import SigmaModel.Proofs.Hist.BirthScore.Words
import SigmaModel.Proofs.Hist.MatchedAgreement.Words
import SigmaModel.Proofs.Hist.InverseEnergy.Collections
import SigmaModel.Proofs.Hist.InverseSupport.Main

/-!
# The restored input under a deletion (for `DelReverseHistoryBias`), P2:L3790–3794
For an active collection the restored input stays in the chart, and deleting a member changes it
only on the sites of that member.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ} {E : Set d.Word} {r : State X Y n} {γ : d.Collection}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- A deletion does not change the other members. -/
theorem erase_apply_of_ne (δ : d.Collection) {j k : J} (h : k ≠ j) :
    Collection.erase δ j k = δ k := by
  unfold Collection.erase
  exact Function.update_of_ne h _ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- A deleted member is absent. -/
theorem erase_apply_self (δ : d.Collection) (j : J) :
    Collection.erase δ j j = Sum.inl () := by
  unfold Collection.erase
  exact Function.update_self _ _ _

theorem undo_mem_chart (hn : 3 ≤ n) (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath)
    (hR : 3 ≤ R) (hRules : RuleProperties d C P c₀ cPath) (hSmooth : RuleSmooth d C P)
    (ha : d.active E r γ) : Collection.undo γ r ∈ d.chart := by
  refine ((HistoryInverseSupport.proof n hn C P c₀ cPath hC hc hcP R hR X Y J d hRules
    hSmooth).1 r ha.1 γ ha.2.1 fun g hg => ?_).1
  exact subset_closure (ha.2.2 g hg).2

omit [DecidableEq X] [DecidableEq Y] in
theorem undo_erase (hRules : RuleProperties d C P c₀ cPath) (ha : d.active E r γ) {j : J}
    {g : d.Word} (hj : γ j = Sum.inr g) :
    d.active E r (Collection.erase γ j) ∧
      ∀ z : X ⊕ Y, d.blockOf z ∉ g.sites →
        joinState (Collection.undo γ r) z =
          joinState (Collection.undo (Collection.erase γ j) r) z := by
  obtain ⟨hadm, hins⟩ := HistoryInverseEnergy.erase_admits ha hj
  obtain ⟨hact, hhist, -, -, hcomp⟩ := hadm
  refine ⟨hact, fun z hz => ?_⟩
  have h := HistoryBirthScore.undo_insert hRules hact.2.1 hhist hcomp r
  rw [hins] at h
  rw [h]
  exact HistoryMatchedAgreement.word_undo_agree d hRules.locality hhist.1 _ z hz

end SigmaModel.DelReverseHistoryBias
