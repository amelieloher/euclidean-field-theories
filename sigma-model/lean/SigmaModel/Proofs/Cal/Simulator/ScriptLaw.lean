module

public import SigmaModel.Proofs.Cal.Simulator.Script

/-!
# Density of a candidate word, for `CalSimulator`, P2:L4633–4635

The independent coordinates of its fixed label sequence give the successive
attempt factors. Restricting the outcome array to the flags of a shape recovers
the word reference measure for that shape.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalSimulator

open Compact Hist HistoryRestrictedRun

noncomputable section

def flagRegion (T : Type*) (b : Bool) : Set (Unit ⊕ T) := {x | x.isRight = b}

theorem measurableSet_flagRegion (T : Type*) [MeasurableSpace T] (b : Bool) :
    MeasurableSet (flagRegion T b) := by
  have hm : Measurable (Sum.isRight : Unit ⊕ T → Bool) :=
    measurable_fun_sum measurable_const measurable_const
  exact hm (MeasurableSet.singleton b)

theorem outcomeReference_restrict {T : Type*} [MeasurableSpace T] (ν : Measure T) (b : Bool) :
    (outcomeReference ν).restrict (flagRegion T b) =
      if b then ν.map Sum.inr else Measure.dirac (Sum.inl ()) := by
  classical
  have hr := measurableSet_flagRegion T b
  rw [outcomeReference, Measure.restrict_add, Measure.restrict_map measurable_inr hr]
  refine Measure.ext fun B hB => ?_
  rw [Measure.add_apply, Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter hr)]
  cases b
  · have he : Sum.inr ⁻¹' flagRegion T false = ∅ := by ext x; simp [flagRegion]
    rw [he, Measure.restrict_empty, Measure.map_zero,
      show (if false then ν.map Sum.inr else Measure.dirac (Sum.inl ())) =
        Measure.dirac (Sum.inl ()) from rfl, Measure.dirac_apply' _ hB]
    simp [flagRegion, Set.indicator_apply]
  · have he : Sum.inr ⁻¹' flagRegion T true = univ := by ext x; simp [flagRegion]
    rw [he, Measure.restrict_univ]
    simp [flagRegion]

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ}

def markSequenceDensity (d : StepData X Y (Site R R) J n) {m : ℕ} (labels : Fin m → J)
    (r : State X Y n) (x : ∀ i, Unit ⊕ (d.rules (labels i)).Mark) : ℝ≥0∞ :=
  sequenceDensity (fun i => outcomeDensity (d.rules (labels i)).pass (d.rules (labels i)).fail)
    (fun i r x => attemptMap ⟨labels i, x.getRight?⟩ r) r x

omit [Fintype J] [NeZero R] in
theorem markSequenceDensity_eq {m : ℕ} (labels : Fin m → J)
    (r : State X Y n) (x : ∀ i, Unit ⊕ (d.rules (labels i)).Mark) (c : J → ℕ) :
    markSequenceDensity d labels r x = HistoryRunLaw.runDens ∅ c r
      (labelledAttempts d labels x) := by
  induction m generalizing r c with
  | zero => rfl
  | succ m ih =>
    let a : Attempt d.rules := ⟨labels 0, (x 0).getRight?⟩
    have hhead : outcomeDensity (d.rules (labels 0)).pass (d.rules (labels 0)).fail r (x 0) =
        HistoryRunLaw.stepDens false a r := by
      unfold a
      cases x 0 <;> rfl
    change outcomeDensity (d.rules (labels 0)).pass (d.rules (labels 0)).fail r (x 0) *
      markSequenceDensity d (fun i : Fin m => labels i.succ) (attemptMap a r)
        (fun i => x i.succ) = _
    rw [hhead, ih _ _ _ (Function.update c a.1 (c a.1 + 1))]
    simp only [labelledAttempts, List.ofFn_succ, HistoryRunLaw.runDens,
      Finset.notMem_empty, decide_false]
    rfl

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurable_outcomeDensity (hn : ∀ j, (d.rules j).Normalized) (j : J) :
    Measurable fun z : State X Y n × (Unit ⊕ (d.rules j).Mark) =>
      outcomeDensity (d.rules j).pass (d.rules j).fail z.1 z.2 := by
  have he : (fun z : State X Y n × (Unit ⊕ (d.rules j).Mark) =>
      outcomeDensity (d.rules j).pass (d.rules j).fail z.1 z.2) =
      fun z => ENNReal.ofReal (Sum.elim (fun _ => (d.rules j).pass z.1)
        (fun x => (d.rules j).fail (z.1,x)) z.2) := by
    funext ⟨r, x⟩
    cases x <;> rfl
  rw [he]
  exact (measurable_factor (hn j) measurable_snd measurable_fst).ennreal_ofReal

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurable_markSequenceDensity {m : ℕ} (hn : ∀ j, (d.rules j).Normalized)
    (labels : Fin m → J) :
    Measurable fun z : State X Y n × (∀ i, Unit ⊕ (d.rules (labels i)).Mark) =>
      markSequenceDensity d labels z.1 z.2 :=
  measurable_sequenceDensity (fun i => measurable_outcomeDensity hn (labels i))
    (fun i => measurable_attemptMap (hn (labels i)) measurable_snd measurable_fst)

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem lintegral_sampledMarks (hd : RuleProperties d C P c₀ cPath)
    (s : Shape J d.budget) (r : State X Y n) (H : Marks d.rules s → ℝ≥0∞)
    (hH : Measurable H) (hFlags : ∀ x, ¬ MarkOK (d := d) s x → H x = 0) :
    ∫⁻ w, H (sampledMarks d C (fun i => (s.2.2 i).1) r w)
        ∂Measure.pi (fun i => streamMeasure d (s.2.2 i).1) =
      ∫⁻ x, markSequenceDensity d (fun i => (s.2.2 i).1) r x * H x
        ∂Measure.pi (markReference (rules := d.rules) s) := by
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hd.normalized j).1
  let ρ (i : Fin s.2.1.val) := outcomeReference (d.rules (s.2.2 i).1).reference
  let ν (i : Fin s.2.1.val) := streamMeasure d (s.2.2 i).1
  have hρ (i : Fin s.2.1.val) : IsFiniteMeasure (ρ i) := by
    unfold ρ outcomeReference
    infer_instance
  have hν (i : Fin s.2.1.val) : IsProbabilityMeasure (ν i) :=
    attemptSeedLaw_probability _
  let a (i : Fin s.2.1.val) := (s.2.2 i).1
  let T : Set (Marks d.rules s) := univ.pi fun i => flagRegion (d.rules (a i)).Mark (s.2.2 i).2
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_flagRegion _ _
  have hden (i : Fin s.2.1.val) (r' : State X Y n) (x : Unit ⊕ (d.rules (a i)).Mark) :
      outcomeDensity (d.rules (a i)).pass (d.rules (a i)).fail r' x ≠ ∞ := by
    cases x <;> exact ENNReal.ofReal_ne_top
  refine (lintegral_sampleSequence ν ρ (fun i => measurable_outcome hd.normalized (a i))
    (fun i => measurable_attemptMap (hd.normalized (a i)) measurable_snd measurable_fst)
    (fun i => measurable_outcomeDensity hd.normalized (a i)) hden
    (fun i r' => outcome_law hd (a i) r') r H hH).trans ?_
  change (∫⁻ x, markSequenceDensity d a r x * H x ∂Measure.pi ρ) =
    ∫⁻ x, markSequenceDensity d a r x * H x ∂Measure.pi (markReference (rules := d.rules) s)
  have hRef : (Measure.pi ρ).restrict T = Measure.pi (markReference (rules := d.rules) s) := by
    change (Measure.pi ρ).restrict (univ.pi fun i =>
      flagRegion (d.rules (a i)).Mark (s.2.2 i).2) = _
    rw [Measure.restrict_pi_pi]
    exact congrArg Measure.pi (funext fun i => outcomeReference_restrict _ _)
  rw [← hRef, ← lintegral_indicator hT]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx]
  · have hm : ¬ MarkOK (d := d) s x := fun h => hx (fun i _ => h i)
    rw [indicator_of_notMem hx, hFlags x hm, mul_zero]

def shapeReference (d : StepData X Y (Site R R) J n) (s : Shape J d.budget) :
    Measure ((s.1 → ℝ) × Marks d.rules s) :=
  (Measure.pi fun _ : s.1 => priorityReference).prod
    (Measure.pi (markReference (rules := d.rules) s))

omit [DecidableEq X] [DecidableEq Y] in
theorem lintegral_candidate (hd : RuleProperties d C P c₀ cPath)
    (s : Shape J d.budget) (r : State X Y n) (H : ((s.1 → ℝ) × Marks d.rules s) → ℝ≥0∞)
    (hH : Measurable H) (hFlags : ∀ p x, ¬ MarkOK (d := d) s x → H (p,x) = 0) :
    ∫⁻ u, H (candidate d C s (r,u)).2 ∂Cal.seedLaw d =
      ∫⁻ y, ENNReal.ofReal (d.forwardDensity ∅ r (⟨s,y⟩ : d.Word)) * H y
        ∂shapeReference d s := by
  let a (i : Fin s.2.1.val) := (s.2.2 i).1
  let e := attemptKeys a
  let G (y : (s.1 → ℝ) × (∀ i, AttemptSeed (d.rules (a i)).Mark)) :=
    H (y.1, sampledMarks d C a r y.2)
  have hG : Measurable G :=
    hH.comp (measurable_fst.prodMk ((measurable_sampledMarks hd.normalized a).comp
      (measurable_const.prodMk measurable_snd)))
  have h := (readCoordinates_law hd.normalized s.1 e (attemptKeys_injective a)).lintegral_comp hG
  change (∫⁻ u, H (candidate d C s (r,u)).2 ∂Cal.seedLaw d) = _
  refine h.trans ?_
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hd.normalized j).1
  have : ∀ i, IsProbabilityMeasure (streamMeasure d (a i)) :=
    fun _ => attemptSeedLaw_probability _
  have : ∀ i, IsProbabilityMeasure (markReference (rules := d.rules) s i) :=
    fun i => HistoryRunLaw.isProbability_markRef hd.normalized (a i) (s.2.2 i).2
  have hm : Measurable fun y : (s.1 → ℝ) × Marks d.rules s =>
      markSequenceDensity d a r y.2 * H y :=
    ((measurable_markSequenceDensity hd.normalized a).comp
      (measurable_const.prodMk measurable_snd)).mul hH
  have hEq (y : (s.1 → ℝ) × Marks d.rules s) :
      ENNReal.ofReal (d.forwardDensity ∅ r (⟨s,y⟩ : d.Word)) =
        markSequenceDensity d a r y.2 :=
    (HistoryRunLaw.ofReal_forwardDensity hd.normalized ∅ r _).trans
      (markSequenceDensity_eq a r y.2 (fun _ => 0)).symm
  change (∫⁻ y, G y ∂(Measure.pi fun _ : s.1 => priorityReference).prod
    (Measure.pi fun i => streamMeasure d (a i))) = _
  simp only [hEq, shapeReference]
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun p => lintegral_sampledMarks hd s r
    (fun x => H (p,x)) (hH.comp measurable_prodMk_left) (hFlags p)

end
end SigmaModel.CalSimulator
