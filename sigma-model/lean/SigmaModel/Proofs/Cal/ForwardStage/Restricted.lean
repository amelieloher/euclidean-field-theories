module

public import SigmaModel.Statements.Cal.Failures
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Stiff.ChainConditional
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Commute
public import SigmaModel.Proofs.Hist.InverseSupport.Histories
public import SigmaModel.Proofs.Hist.Reconstruction.Restricted
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
import SigmaModel.Proofs.Hist.SelectedMarks.Proof

/-!
# Restricted runs for the forward-stage estimate, P2:L4633–4640
The two unrestricted runs are compared to their respective restrictions using
the path estimate with a single input and a single seed array.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.CalForwardStage

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

private theorem subset_neighbourhood (A : Finset (Site R R)) (r : ℕ) :
    A ⊆ Compact.neighbourhood A r := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by simp [siteDist]⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem near_centre_patch (h : RuleProperties d C P c₀ cPath)
    (A : Finset (Site R R)) {m r : ℕ}
    (hm : m + 4 * ⌈logarithmic C P d.b⌉₊ ≤ r) {j : J}
    (hj : j ∈ Cal.selectNear d A m) :
    (d.rules j).centre ∈ Compact.neighbourhood A r ∧
      (d.rules j).patch ⊆ Compact.neighbourhood A r := by
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨hyj, hyA⟩ := Finset.mem_inter.mp hy
  obtain ⟨_, x, hxA, hyx⟩ := Finset.mem_filter.mp hyA
  let t := ⌈logarithmic C P d.b⌉₊
  have hyc : siteDist (d.rules j).centre y ≤ 2*t :=
    ChainConditional.siteDist_le_of_mem_ball (h.patch j hyj)
  have hcx := CompactLocalCentres.siteDist_triangle (d.rules j).centre y x
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxA, by omega⟩, ?_⟩
  intro z hz
  have hcz : siteDist (d.rules j).centre z ≤ 2*t :=
    ChainConditional.siteDist_le_of_mem_ball (h.patch j hz)
  have hzc : siteDist z (d.rules j).centre ≤ 2*t := by
    rwa [ChainConditional.siteDist_flip]
  have hzx := CompactLocalCentres.siteDist_triangle z (d.rules j).centre x
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxA, by omega⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem runState_agree (h : RuleProperties d C P c₀ cPath)
    (U : Finset (Site R R)) (word : List (Attempt d.rules))
    (hp : ∀ a ∈ word, (d.rules a.1).patch ⊆ U) {r r' : State X Y n}
    (ha : d.Agree U r r') : d.Agree U (runState r word) (runState r' word) := by
  induction word generalizing r r' with
  | nil => exact ha
  | cons a word ih =>
    apply ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    intro x hx
    by_cases hw : HistoryPrefixEndpoints.Writes a x
    · exact HistoryPrefixEndpoints.apply_congr h.locality a hw
        (fun y hy => ha y (hp a List.mem_cons_self hy))
    · rw [HistoryPrefixEndpoints.apply_of_not_writes h.locality a r hw,
        HistoryPrefixEndpoints.apply_of_not_writes h.locality a r' hw]
      exact ha x hx

omit [DecidableEq X] [DecidableEq Y] in
theorem restricted_agree (h : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d}
    (hG : G.Valid d) (A : Finset (Site R R)) {m r : ℕ}
    (hm : m + 4 * ⌈logarithmic C P d.b⌉₊ ≤ r)
    {z z' : State X Y n × Cal.Seeds d}
    (ha : d.Agree (Compact.neighbourhood A r) z.1 z'.1)
    (hu : ∀ j, (d.rules j).centre ∈ Compact.neighbourhood A r → z.2 j = z'.2 j)
    (hw : (G (Cal.selectNear d A m) z).Valid ∧
      (G (Cal.selectNear d A m) z).1.1 = Cal.selectNear d A m) :
    d.Agree A (Cal.simOutput d G (Cal.selectNear d A m) z.1 z.2)
      (Cal.simOutput d G (Cal.selectNear d A m) z'.1 z'.2) := by
  let S := Cal.selectNear d A m
  have hpatch : ∀ j ∈ S, (d.rules j).patch ⊆ Compact.neighbourhood A r :=
    fun j hj => (near_centre_patch h A hm hj).2
  have he : G S z = G S z' :=
    (hG S).2.2 z.1 z'.1 z.2 z'.2
      (fun x hx => by
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact ha x (hpatch j hj hxj))
      (fun j hj => hu j (near_centre_patch h A hm hj).1)
  change d.Agree A (runState z.1 (G S z).attempts) (runState z'.1 (G S z').attempts)
  rw [← he]
  have hstay := runState_agree h (Compact.neighbourhood A r) (G S z).attempts
    (fun a ha => hpatch a.1 (by
      change a.1 ∈ Cal.selectNear d A m
      rw [← hw.2]
      exact HistoryInverseSupport.label_mem _ hw.1 a ha)) ha
  exact fun x hx => hstay x (subset_neighbourhood A r hx)

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_simOutput (h : RuleProperties d C P c₀ cPath)
    {G : Cal.Simulator d} (hG : G.Valid d) (S : Finset J) :
    Measurable (fun z : State X Y n × Cal.Seeds d => Cal.simOutput d G S z.1 z.2) :=
  (HistoryRunLaw.measurable_finish h.normalized).fst.comp
    (measurable_fst.prodMk (hG S).1)

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_simulator_valid (h : RuleProperties d C P c₀ cPath)
    {G : Cal.Simulator d} (hG : G.Valid d) (S : Finset J) :
    ∀ᵐ z ∂d.input.prod (Cal.seedLaw d), (G S z).Valid ∧ (G S z).1.1 = S := by
  have hm := HistoryRestrictedRun.measurableSet_valid (d := d) S
  have hmap := (hG S).2.1
  change ∀ᵐ z ∂d.input.prod (Cal.seedLaw d),
    (fun u : State X Y n × d.Word => u.2 ∈ {g | g.Valid ∧ g.1.1 = S}) (z.1, G S z)
  rw [← ae_map_iff (measurable_fst.prodMk (hG S).1).aemeasurable (measurable_snd hm), hmap]
  have := HistorySelectedMarks.isProbability_priority
  have hmark : ∀ s : Shape J d.budget, ∀ i,
      IsProbabilityMeasure (markReference (rules := d.rules) s i) :=
    fun s i => HistorySelectedMarks.isProbability_mref d h.normalized (s.2.2 i)
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    infer_instance
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((Measure.quasiMeasurePreserving_snd (μ := d.input)).ae (ae_restrict_mem hm))

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurableSet_agree {Z : Type*} [MeasurableSpace Z]
    {f g : Z → State X Y n} (hf : Measurable f) (hg : Measurable g)
    (A : Finset (Site R R)) :
    MeasurableSet {z | d.Agree A (f z) (g z)} := by
  have he (i : X ⊕ Y) : Measurable fun r : State X Y n => joinState r i := by
    cases i with
    | inl x => exact (measurable_pi_apply x).comp measurable_fst
    | inr y => exact (measurable_pi_apply y).comp measurable_snd
  have hs : MeasurableSet (⋂ i : X ⊕ Y, ⋂ _ : d.blockOf i ∈ A,
      {z | joinState (f z) i = joinState (g z) i}) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((he i).comp hf) ((he i).comp hg)
  simpa only [Set.iInter_ofPred, StepData.Agree] using hs

@[expose] def badSet (G : Cal.Simulator d) (A : Finset (Site R R)) (m : ℕ) :
    Set (State X Y n × Cal.Seeds d) :=
  {z | ¬ d.Agree A (Cal.simOutput d G Finset.univ z.1 z.2)
      (Cal.simOutput d G (Cal.selectNear d A m) z.1 z.2)}

omit [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_bad (h : RuleProperties d C P c₀ cPath)
    {G : Cal.Simulator d} (hG : G.Valid d) (A : Finset (Site R R)) (m : ℕ) :
    MeasurableSet (badSet G A m) :=
  (measurableSet_agree (measurable_simOutput h hG _) (measurable_simOutput h hG _) A).compl

omit [DecidableEq X] [DecidableEq Y] [LinearOrder J] in
theorem diagonal_bad (G : Cal.Simulator d) [IsProbabilityMeasure d.input]
    [IsProbabilityMeasure (Cal.seedLaw d)] (A : Finset (Site R R)) (m : ℕ) (M : ℝ)
    (hpath :
      let D := d.input.map (fun z => (z,z))
      let event := {z : (State X Y n × State X Y n) × Cal.Seeds d |
        d.Agree (Compact.neighbourhood A m) z.1.1 z.1.2 ∧
        ¬ d.Agree A (Cal.simOutput d G Finset.univ z.1.1 z.2)
          (Cal.simOutput d G (Cal.selectNear d A m) z.1.2 z.2)}
      MeasurableSet event ∧ (D.prod (Cal.seedLaw d)).real event ≤ M) :
    (d.input.prod (Cal.seedLaw d)).real (badSet G A m) ≤ M := by
  have hf : Measurable (fun z : State X Y n => (z,z)) :=
    measurable_id.prodMk measurable_id
  have hf' : Measurable (Prod.map (fun z : State X Y n => (z,z)) (id : Cal.Seeds d → _)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have he := hpath.2
  rw [← (Measure.map_id (μ := Cal.seedLaw d)), Measure.map_prod_map _ _ hf measurable_id,
    measureReal_def, Measure.map_apply hf' hpath.1] at he
  simpa only [measureReal_def, badSet, Set.preimage_ofPred_eq, Prod.map, id_eq, StepData.Agree,
    implies_true, eq_self, forall_const, true_and] using he

end SigmaModel.CalForwardStage
