module

public import SigmaModel.Statements.Cal.SimulatorSteps
public import SigmaModel.Proofs.Hist.Omission.Measurable
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Measurability

/-!
# Runs of the simulator and their failing labels
For `CalManyBound`, P2:L4780–4793. Measurability of the outputs, the almost sure properties of the
inputs and of the failing labels, and the failure bound of one restricted run for every set of
labels. The two runs are combined by `union_of_two`, which uses no independence.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalManyBound

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The labels which fail in the run of the simulator on the selection T. -/
@[expose] def failed (G : Cal.Simulator d) (T : Finset J) (z : State X Y n × Cal.Seeds d) :
    Finset J :=
  (G T z).1.failures

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_shape (p : Shape J d.budget → Prop) :
    MeasurableSet {g : d.Word | p g.1} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
  change MeasurableSet {_x : (s.1 → ℝ) × Marks d.rules s | p s}
  exact MeasurableSet.const _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_failed {G : Cal.Simulator d} (hG : G.Valid d) (T : Finset J)
    (p : Finset J → Prop) : MeasurableSet {z | p (failed G T z)} :=
  (hG T).1 (measurableSet_shape fun s => p s.failures)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_failed₂ {G : Cal.Simulator d} (hG : G.Valid d) (S T : Finset J)
    (p : Finset J → Finset J → Prop) :
    MeasurableSet {z | p (failed G S z) (failed G T z)} := by
  have e : {z | p (failed G S z) (failed G T z)} =
      ⋃ A : Finset J, {z | failed G S z = A} ∩ {z | p A (failed G T z)} := by
    ext z
    simp
  rw [e]
  exact MeasurableSet.iUnion fun A =>
    (measurableSet_failed hG S (· = A)).inter (measurableSet_failed hG T (p A))

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_simOutput (hr : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d}
    (hG : G.Valid d) (S : Finset J) :
    Measurable fun z : State X Y n × Cal.Seeds d => Cal.simOutput d G S z.1 z.2 :=
  measurable_fst.comp ((HistorySiteOmission.measurable_finish hr.normalized).comp
    (measurable_fst.prodMk (hG S).1))

omit [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_differ (hr : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d}
    (hG : G.Valid d) (S T : Finset J) (A : Finset (Site R R)) :
    MeasurableSet {z : State X Y n × Cal.Seeds d |
      ¬ d.Agree A (Cal.simOutput d G S z.1 z.2) (Cal.simOutput d G T z.1 z.2)} := by
  have hj : ∀ (U : Finset J) (w : X ⊕ Y), Measurable fun z : State X Y n × Cal.Seeds d =>
      joinState (Cal.simOutput d G U z.1 z.2) w := by
    intro U w
    have h := measurable_simOutput hr hG U
    cases w with
    | inl x => exact (measurable_pi_apply x).comp (measurable_fst.comp h)
    | inr y => exact (measurable_pi_apply y).comp (measurable_snd.comp h)
  have e : {z : State X Y n × Cal.Seeds d |
      d.Agree A (Cal.simOutput d G S z.1 z.2) (Cal.simOutput d G T z.1 z.2)} =
      ⋂ w : X ⊕ Y, ⋂ (_ : d.blockOf w ∈ A), {z : State X Y n × Cal.Seeds d |
        joinState (Cal.simOutput d G S z.1 z.2) w =
          joinState (Cal.simOutput d G T z.1 z.2) w} := by
    ext z
    rw [Set.mem_iInter₂]
    rfl
  refine MeasurableSet.compl (s := {z : State X Y n × Cal.Seeds d |
    d.Agree A (Cal.simOutput d G S z.1 z.2) (Cal.simOutput d G T z.1 z.2)}) ?_
  rw [e]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (hj S w) (hj T w)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem sfinite_input : SFinite d.input := by
  unfold StepData.input normalize StepData.area
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem probability_seedLaw (hr : RuleProperties d C P c₀ cPath) :
    IsProbabilityMeasure (Cal.seedLaw d) := by
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hr.normalized j).1
  unfold Cal.seedLaw
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_inWeight (hr : RuleProperties d C P c₀ cPath) :
    ∀ᵐ r ∂d.input, 0 < d.inWeight r := by
  have hm := HistoryPrefixEndpoints.measurable_inWeight hr
  have h : ∀ᵐ r ∂d.area.withDensity (fun r => ENNReal.ofReal (d.inWeight r)),
      0 < d.inWeight r := by
    rw [ae_withDensity_iff hm.ennreal_ofReal]
    exact ae_of_all _ fun r hr => by
      rwa [ne_eq, ENNReal.ofReal_eq_zero, not_le] at hr
  unfold StepData.input normalize
  exact Measure.ae_smul_measure h _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset (g : d.Word) (h : g.Valid) : g.1.failures ⊆ g.1.1 := by
  have pending : ∀ k, g.pending k ⊆ g.1.1 := by
    intro k
    unfold Word.pending
    refine List.foldlRecOn (motive := fun S => S ⊆ g.1.1) _ _ subset_rfl fun S hS a _ => ?_
    cases a.2 with
    | none => exact (Finset.erase_subset _ _).trans hS
    | some _ => exact Finset.union_subset hS Finset.inter_subset_right
  intro j hj
  unfold Shape.failures at hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
  exact pending _ (h.2.1 i).1

omit [DecidableEq X] [DecidableEq Y] in
theorem sfinite_words (hr : RuleProperties d C P c₀ cPath) :
    SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
  have : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsProbabilityMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    have := (hr.normalized (s.2.2 i).1).1
    unfold markReference
    split_ifs
    · exact (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 this
    · infer_instance
  have : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    infer_instance
  unfold wordReference
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_failed_subset (hr : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d}
    (hG : G.Valid d) (T : Finset J) :
    ∀ᵐ z ∂d.input.prod (Cal.seedLaw d), failed G T z ⊆ T := by
  have : SFinite d.input := sfinite_input
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := sfinite_words hr
  have hmap : Measurable fun z : State X Y n × Cal.Seeds d => (z.1, G T z) :=
    measurable_fst.prodMk (hG T).1
  have h0 : ∀ᵐ w ∂d.input.prod (wordReference.restrict {g : d.Word | g.Valid ∧ g.1.1 = T}),
      w.2.1.failures ⊆ T := by
    rw [ae_iff]
    have e : {w : State X Y n × d.Word | ¬ w.2.1.failures ⊆ T} =
        Set.univ ×ˢ {g : d.Word | ¬ g.1.failures ⊆ T} := by
      ext w
      simp
    rw [e, Measure.prod_prod,
      Measure.restrict_apply (measurableSet_shape fun s => ¬ s.failures ⊆ T)]
    have e' : {g : d.Word | ¬ g.1.failures ⊆ T} ∩ {g : d.Word | g.Valid ∧ g.1.1 = T} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun g hg => hg.1 ?_
      exact (failures_subset g hg.2.1).trans hg.2.2.le
    rw [e', measure_empty, mul_zero]
  have h : ∀ᵐ w ∂d.restrictedRunLaw T ∅, w.2.1.failures ⊆ T :=
    (withDensity_absolutelyContinuous _ _).ae_le h0
  rw [← (hG T).2.1] at h
  exact ae_of_ae_map hmap.aemeasurable h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The law of the failing labels of one run is that of the restricted run. -/
theorem failed_law {G : Cal.Simulator d} (hG : G.Valid d) (T I : Finset J) :
    (d.input.prod (Cal.seedLaw d)).real {z | I ⊆ failed G T z} =
      (d.restrictedRunLaw T ∅).real {w | I ⊆ w.2.1.failures} := by
  have hmap : Measurable fun z : State X Y n × Cal.Seeds d => (z.1, G T z) :=
    measurable_fst.prodMk (hG T).1
  have hm : MeasurableSet {w : State X Y n × d.Word | I ⊆ w.2.1.failures} :=
    measurable_snd (measurableSet_shape fun s => I ⊆ s.failures)
  rw [← (hG T).2.1, map_measureReal_apply hmap hm]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The bound for one run, for every set of labels, inside the selection or not. -/
theorem one_run (hr : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d} (hG : G.Valid d)
    {κ : ℝ}
    (count : ∀ T I : Finset J, I ⊆ T →
      (d.restrictedRunLaw T ∅).real {w | I ⊆ w.2.1.failures} ≤ Real.exp (-κ * I.card))
    (T V : Finset J) :
    (d.input.prod (Cal.seedLaw d)).real {z | V ⊆ failed G T z} ≤
      Real.exp (-(κ / 2)) ^ (2 * V.card) := by
  by_cases hV : V ⊆ T
  · rw [failed_law hG, ← Real.exp_nat_mul]
    refine (count T V hV).trans (le_of_eq (congrArg _ ?_))
    push_cast
    ring
  · have h0 : (d.input.prod (Cal.seedLaw d)) {z | V ⊆ failed G T z} = 0 :=
      measure_mono_null (fun z hz h => hV (Finset.Subset.trans hz h))
        (ae_iff.mp (ae_failed_subset hr hG T))
    rw [measureReal_def, h0, ENNReal.toReal_zero]
    positivity

end SigmaModel.CalManyBound
