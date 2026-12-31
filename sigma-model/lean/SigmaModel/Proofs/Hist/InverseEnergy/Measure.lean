module

public import SigmaModel.Proofs.Hist.InverseEnergy.Collections
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSigma
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Measurable data for HistoryInverseEnergy (P2:L2054–2058, P2:L2082) -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

abbrev wordMeasure (d : StepData X Y (Site R R) J n) : Measure d.Word :=
  historyReference (rules := d.rules) (budget := d.budget) d.cap

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem wordMeasure_finite (h : ∀ j, IsProbabilityMeasure (d.rules j).reference) :
    IsFiniteMeasure (wordMeasure d) := by
  classical
  let (j : J) : IsProbabilityMeasure (d.rules j).reference := h j
  let : Fintype (Shape J d.budget) := Fintype.ofFinite _
  have : IsFiniteMeasure priorityReference := by
    constructor
    simp [priorityReference, Real.volume_Icc]
  have (s : Shape J d.budget) (i : Fin s.2.1.val) :
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    unfold markReference
    split
    · exact Measure.isFiniteMeasure_map _ _
    · infer_instance
  unfold wordMeasure historyReference wordReference
  rw [Measure.sum_fintype]
  have (s : Shape J d.budget) : IsFiniteMeasure
      (((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := d.rules) s))).map (Sigma.mk s : _ → d.Word)) :=
    Measure.isFiniteMeasure_map _ _
  infer_instance

omit [Fintype X] [Fintype Y] [Fintype J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_erase (j : J) : Measurable (fun γ : d.Collection => Collection.erase γ j) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k = j
  · subst k
    simp [Collection.erase]
  · simpa [Collection.erase, Function.update_of_ne hk] using
      (measurable_pi_apply k : Measurable (fun γ : d.Collection => γ k))


private def slot (g : d.Word) : Option J :=
  if h : g.1.failures.Nonempty then some (g.1.failures.min' h) else none

omit [Fintype X] [Fintype Y] [Fintype J] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_insert :
    Measurable (fun p : d.Collection × d.Word => Collection.insert p.1 p.2) := by
  classical
  apply Measurable.of_eval
  intro k
  have hm : MeasurableSet {g : d.Word | slot g = some k} := by
    apply MovesMixture.measurableSet_sigma_iff.mpr
    intro s
    change MeasurableSet {p | slot (⟨s, p⟩ : d.Word) = some k}
    simp only [slot]
    exact MeasurableSet.const ((if h : s.failures.Nonempty then
      some (s.failures.min' h) else none) = some k)
  have he (p : d.Collection × d.Word) :
      Collection.insert p.1 p.2 k = if slot p.2 = some k then Sum.inr p.2 else p.1 k := by
    unfold Collection.insert slot
    by_cases hs : p.2.1.failures.Nonempty
    · rw [dite_eq_left hs, dite_eq_left hs, Function.update_apply]
      by_cases hk : k = p.2.1.failures.min' hs
      · rw [ite_eq_left hk, ite_eq_left (congrArg some hk.symm)]
      · rw [ite_eq_right hk, ite_eq_right (fun he => hk (Option.some.inj he).symm)]
    · rw [dite_eq_right hs, dite_eq_right hs]
      rfl
  simp only [he]
  exact Measurable.ite (hm.preimage measurable_snd) (measurable_inr.comp measurable_snd)
    ((measurable_pi_apply k).comp measurable_fst)

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_shape_fun {A : Type*} [MeasurableSpace A]
    (f : Shape J d.budget → A) : Measurable (fun g : d.Word => f g.1) := by
  intro s hs
  apply MovesMixture.measurableSet_sigma_iff.mpr
  intro i
  exact MeasurableSet.const (f i ∈ s)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_member_sum {A : Type*} [AddCommMonoid A] [MeasurableSpace A]
    [MeasurableAdd₂ A] {f : d.Collection × d.Word → A} (hf : Measurable f) :
    Measurable (fun γ : d.Collection => ∑ j : J, match γ j with
      | Sum.inl _ => 0
      | Sum.inr g => f (Collection.erase γ j, g)) := by
  classical
  apply Finset.measurable_sum
  intro j _
  let l : (Unit ⊕ d.Word) × d.Collection → A := fun z =>
    match z.1 with
    | Sum.inl _ => 0
    | Sum.inr g => f (Collection.erase z.2 j, g)
  have hl : Measurable l := by
    have hm := ((measurable_const : Measurable (fun _ : Unit × d.Collection => (0 : A))).sumElim
      (hf.comp ((measurable_erase j |>.comp measurable_snd).prodMk measurable_fst))).comp
        (MeasurableEquiv.sumProdDistrib Unit d.Word d.Collection).measurable
    convert hm using 1
    funext ⟨z, γ⟩
    cases z <;> rfl
  exact hl.comp ((measurable_pi_apply j).prodMk
    (measurable_id : Measurable (id : d.Collection → d.Collection)))
end

end SigmaModel.HistoryInverseEnergy
