module

public import SigmaModel.Statements.Cal.SimulatorSteps
import SigmaModel.Proofs.Hist.InverseSupport.Histories
import SigmaModel.Proofs.Hist.PrefixEndpoints.Measurability
import SigmaModel.Proofs.Hist.Reconstruction.Restricted
import SigmaModel.Proofs.Hist.RunLaw.Step

/-! # Simulator events and marginals for `CalPathBound`, P2:L4635–4637 -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPathBound

open Compact Hist

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}
  {G : Cal.Simulator d}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem seed_probability (h : ∀ j, (d.rules j).Normalized) :
    IsProbabilityMeasure (Cal.seedLaw d) := by
  let (j : J) : IsProbabilityMeasure (d.rules j).reference := (h j).1
  unfold Cal.seedLaw
  infer_instance

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_simOutput (h : ∀ j, (d.rules j).Normalized) (hG : G.Valid d)
    (S : Finset J) :
    Measurable (fun z : State X Y n × Cal.Seeds d => Cal.simOutput d G S z.1 z.2) := by
  have hrun : Measurable (fun z : State X Y n × d.Word => runState z.1 z.2.attempts) := by
    apply HistoryRestrictedRun.measurable_prod_sigma
    intro s
    exact (HistoryRunLaw.measurable_runState h (fun i => (s.2.2 i).1)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact hrun.comp (measurable_fst.prodMk (hG S).1)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem measurable_joinState (i : X ⊕ Y) :
    Measurable (fun r : State X Y n => joinState r i) := by
  cases i with
  | inl x => exact (measurable_pi_apply x).comp measurable_fst
  | inr y => exact (measurable_pi_apply y).comp measurable_snd

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurableSet_agree {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → State X Y n}
    (hf : Measurable f) (hg : Measurable g) (A : Finset (Site R R)) :
    MeasurableSet {z | d.Agree A (f z) (g z)} := by
  classical
  have he : {z | d.Agree A (f z) (g z)} =
      ⋂ i, ⋂ _h : d.blockOf i ∈ A, {z | joinState (f z) i = joinState (g z) i} := by
    ext z
    simp [StepData.Agree]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((measurable_joinState i).comp hf) ((measurable_joinState i).comp hg)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem ae_inWeight_pos (hw : Measurable d.inWeight) : ∀ᵐ r ∂d.input, 0 < d.inWeight r := by
  unfold StepData.input SigmaModel.normalize
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff hw.ennreal_ofReal]
  exact Filter.Eventually.of_forall fun _ hr => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hr)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem ae_failures_subset (h : ∀ j, (d.rules j).Normalized) (S : Finset J) :
    ∀ᵐ z ∂d.restrictedRunLaw S ∅, z.2.1.failures ⊆ S := by
  have := HistoryPrefixRun.isFinite_wordReference h
  unfold StepData.restrictedRunLaw
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have hvalid := ae_restrict_mem (μ := wordReference)
    (HistoryRestrictedRun.measurableSet_valid (d := d) S)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := d.input)).ae hvalid] with z hz
  exact (HistoryInverseSupport.failures_subset z.2 hz.1).trans hz.2.le

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurableSet_word_shape (p : Shape J d.budget → Prop) :
    MeasurableSet {z : State X Y n × d.Word | p z.2.1} := by
  have hm : MeasurableSet {g : d.Word | p g.1} := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
    change MeasurableSet {z : (s.1 → ℝ) × Marks d.rules s | p s}
    exact MeasurableSet.const _
  exact measurable_snd hm

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem restricted_failure_le (h : ∀ j, (d.rules j).Normalized) {S I : Finset J} {a : ℝ}
    (hcount : ∀ K ⊆ S, (d.restrictedRunLaw S ∅).real
      {z | K ⊆ z.2.1.failures} ≤ Real.exp (-a * K.card)) :
    (d.restrictedRunLaw S ∅).real {z | I ⊆ z.2.1.failures} ≤ Real.exp (-a * I.card) := by
  by_cases hI : I ⊆ S
  · exact hcount I hI
  · have he : {z : State X Y n × d.Word | I ⊆ z.2.1.failures} =ᵐ[d.restrictedRunLaw S ∅] ∅ := by
      filter_upwards [ae_failures_subset h S] with z hz
      change (I ⊆ z.2.1.failures) = False
      exact eq_false fun hi => hI (hi.trans hz)
    rw [measureReal_congr he, measureReal_empty]
    exact (Real.exp_pos _).le

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_label_failure {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → State X Y n × Cal.Seeds d} (hf : Measurable f) (hG : G.Valid d)
    (S : Finset J) (j : J) :
    MeasurableSet {z | j ∈ (G S (f z)).1.failures} :=
  (measurableSet_word_shape (fun s => j ∈ s.failures)).preimage
    ((measurable_fst.prodMk (hG S).1).comp hf)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem simulator_failure_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → State X Y n × Cal.Seeds d} (hf : Measurable f)
    (hmap : μ.map f = d.input.prod (Cal.seedLaw d))
    (h : ∀ j, (d.rules j).Normalized) (hG : G.Valid d) (S : Finset J) {a : ℝ}
    (hcount : ∀ K ⊆ S, (d.restrictedRunLaw S ∅).real
      {z | K ⊆ z.2.1.failures} ≤ Real.exp (-a * K.card)) (I : Finset J) :
    μ.real {z | I ⊆ (G S (f z)).1.failures} ≤ Real.exp (-a * I.card) := by
  let g : State X Y n × Cal.Seeds d → State X Y n × d.Word := fun z => (z.1, G S z)
  have hg : Measurable g := measurable_fst.prodMk (hG S).1
  have hlaw : μ.map (g ∘ f) = d.restrictedRunLaw S ∅ := by
    rw [← Measure.map_map hg hf, hmap]
    exact (hG S).2.1
  have he := Measure.map_apply (μ := μ) (hg.comp hf)
    (measurableSet_word_shape (fun s => I ⊆ s.failures))
  rw [hlaw] at he
  calc
    _ = (d.restrictedRunLaw S ∅).real {z | I ⊆ z.2.1.failures} :=
      (congrArg ENNReal.toReal he).symm
    _ ≤ _ := restricted_failure_le h hcount

end

end SigmaModel.CalPathBound
