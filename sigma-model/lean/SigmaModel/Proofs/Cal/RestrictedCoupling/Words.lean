module

public import SigmaModel.Statements.Cal.ForwardSteps
public import SigmaModel.Proofs.Hist.Reconstruction.Restricted
public import SigmaModel.Proofs.Hist.RunLaw.Mass

/-!
# Locality and total mass of the word law of a restricted selection
For `CalRestrictedCoupling`, P2:L4780–4793. A word on the labels `S` reads and changes the field
only on the patches of `S`. From a state of the input support its density has total mass one.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The pending labels of a word stay in its initial label set. -/
theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Hist.Word.pending
  refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ subset_rfl fun A hA a _ => ?_
  split
  · exact (Finset.erase_subset _ _).trans hA
  · exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem attempt_label_mem {g : d.Word} (hg : g.Valid) (i : Fin g.1.2.1.val) :
    (g.attempt i).1 ∈ g.1.1 :=
  pending_subset g i.val (hg.2.1 i).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- Agreement on a set which contains the patch is kept by an attempt. -/
theorem agree_attemptMap (h : ∀ j, (d.rules j).Local) {W : Finset (Site R R)}
    {a : Attempt d.rules} (ha : (d.rules a.1).patch ⊆ W) {r r' : State X Y n}
    (hr : d.Agree W r r') : d.Agree W (attemptMap a r) (attemptMap a r') := by
  obtain ⟨j, _ | mark⟩ := a
  · exact hr
  obtain ⟨hmov, hfix1, hfix2, hloc⟩ := h j
  have hp := hloc r r' (fun x hx => hr (Sum.inl x) (ha hx))
    (fun y hy => hr (Sum.inr y) (ha hy))
  intro z hz
  change joinState ((d.rules j).map mark r) z = joinState ((d.rules j).map mark r') z
  cases z with
  | inl x =>
    change ((d.rules j).map mark r).1 x = ((d.rules j).map mark r').1 x
    by_cases hx : d.block x ∈ (d.rules j).moving
    · exact hp.2.2.1 mark x hx
    · rw [hfix1 r mark x hx, hfix1 r' mark x hx]
      exact hr (Sum.inl x) hz
  | inr y =>
    change ((d.rules j).map mark r).2 y = ((d.rules j).map mark r').2 y
    by_cases hy : d.obsBlock y ∈ (d.rules j).moving
    · exact hp.2.2.2 mark y hy
    · rw [hfix2 r mark y hy, hfix2 r' mark y hy]
      exact hr (Sum.inr y) hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_runState (h : ∀ j, (d.rules j).Local) {W : Finset (Site R R)}
    (l : List (Attempt d.rules)) (hl : ∀ a ∈ l, (d.rules a.1).patch ⊆ W) {r r' : State X Y n}
    (hr : d.Agree W r r') : d.Agree W (runState r l) (runState r' l) := by
  induction l generalizing r r' with
  | nil => exact hr
  | cons a l ih =>
    exact ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      (agree_attemptMap h (hl a List.mem_cons_self) hr)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The density of a word reads the state only on the patches of its attempts. -/
theorem forwardDensity_congr (h : ∀ j, (d.rules j).Local) {W : Finset (Site R R)}
    {g : d.Word} (hg : ∀ a ∈ g.attempts, (d.rules a.1).patch ⊆ W) {r r' : State X Y n}
    (hr : d.Agree W r r') : d.forwardDensity ∅ r g = d.forwardDensity ∅ r' g := by
  unfold StepData.forwardDensity
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : g.attempt i ∈ g.attempts := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hpre : d.Agree W (runState r (g.attempts.take i.val))
      (runState r' (g.attempts.take i.val)) :=
    agree_runState h _ (fun a ha => hg a (List.mem_of_mem_take ha)) hr
  have hpatch := hg _ hi
  have hp := (h (g.attempt i).1).2.2.2 (runState r (g.attempts.take i.val))
    (runState r' (g.attempts.take i.val)) (fun x hx => hpre (Sum.inl x) (hpatch hx))
    (fun y hy => hpre (Sum.inr y) (hpatch hy))
  dsimp only
  split
  · rfl
  · split
    · exact hp.1
    · exact hp.2.1 _

omit [DecidableEq X] [DecidableEq Y] in
/-- From a state of the input support the words on `S` have total mass one. -/
theorem wordLaw_univ (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (S : Finset J) : Cal.wordLaw d S r Set.univ = 1 := by
  have he := HistoryRestrictedRun.lintegral_erase (d := d) h ∅ hr
    (ψ := fun _ => 1) measurable_const S
  simp only [HistoryRestrictedRun.term, mul_one] at he
  unfold Cal.wordLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← he]
  exact HistoryRunLaw.lintegral_fullWords h.normalized _ r
    (HistoryRunLaw.attempts_le_budget h hr)

end SigmaModel.CalRestrictedCoupling
