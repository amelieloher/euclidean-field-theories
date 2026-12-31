module

public import SigmaModel.Defs.Tilt.Descent
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Proofs.Tilt.TiltFiniteGlue

/-!
# The failures of a descent and of its records (for `TiltPathTerm`, P2:L5722–5725)

The failed labels of the word of a draw occur in the record of the draw. A descent between two
levels has records at these steps only; with `TiltFiniteGlue` it gives a coupling of the records
from a finer level `k` under which the failure of the prescribed labels has the probability which
it has under the descent.

The proofs follow `Proofs/Tilt/LargeComponents/Records.lean` (same project, the proof of
`TiltLargeComponents`), which has these facts with one set of labels at one step.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathTerm

section Words

variable {X Y B J : Type} [DecidableEq B] [Fintype X] [Fintype Y] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J] {n R : ℕ} [NeZero R]

/-- Every failed label of a word is recorded by the collection of the word, in the history of
the least label of its component. -/
theorem failures_subset_failedLabels (d : Hist.StepData X Y (Site R R) J n) (g : d.Word) :
    g.1.failures ⊆ failedLabels d g.collection := by
  classical
  intro k hk
  have hne : (g.component k).Nonempty := ⟨k, HistoryRunLaw.mem_component.mpr ⟨hk, .refl⟩⟩
  set j := (g.component k).min' hne with hj
  have hjk : j ∈ g.component k := Finset.min'_mem _ _
  obtain ⟨hjF, hkj⟩ := HistoryRunLaw.mem_component.mp hjk
  have hkj' : k ∈ g.component j :=
    HistoryRunLaw.mem_component.mpr ⟨hk, HistoryRunLaw.reach_symm hkj⟩
  have hmin : ∀ l ∈ g.component j, j ≤ l := fun l hl => by
    obtain ⟨hlF, hjl⟩ := HistoryRunLaw.mem_component.mp hl
    exact Finset.min'_le _ _ (HistoryRunLaw.mem_component.mpr ⟨hlF, hkj.trans hjl⟩)
  have hcol : g.collection j =
      Sum.inr (g.restrict (Hist.neighbourhood d.rules (g.component j))) := by
    unfold Hist.Word.collection
    exact ite_eq_left ⟨hjF, hmin⟩
  have hres : (g.restrict (Hist.neighbourhood d.rules (g.component j))).1.failures =
      g.component j := (HistoryRunLaw.failures_restrict _ _).trans
    (HistoryRunLaw.failures_inter_neighbourhood g j)
  unfold failedLabels Hist.members
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨j, by rw [hcol]; rfl, ?_⟩
  rw [hcol]
  change k ∈ (g.restrict (Hist.neighbourhood d.rules (g.component j))).1.failures
  rwa [hres]

/-- The event that a label is recorded as failed is measurable. -/
theorem measurableSet_mem_failedLabels (d : Hist.StepData X Y (Site R R) J n) (a : J) :
    MeasurableSet {γ : d.Collection | a ∈ failedLabels d γ} := by
  classical
  have hw : MeasurableSet {g : d.Word | a ∈ g.1.failures} :=
    MovesMixture.measurableSet_sigma_iff.mpr fun s => MeasurableSet.const (a ∈ s.failures)
  have h : {γ : d.Collection | a ∈ failedLabels d γ} =
      ⋃ j : J, (fun γ : d.Collection => γ j) ⁻¹'
        (Sum.inr '' {g : d.Word | a ∈ g.1.failures}) := by
    ext γ
    unfold failedLabels Hist.members
    simp only [Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_preimage, Set.mem_image]
    refine exists_congr fun j => ?_
    rcases hj : γ j with u | g
    · simp
    · simp
  rw [h]
  exact MeasurableSet.iUnion fun j => (measurable_pi_apply j) hw.inr_image

end Words

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem failures_subset_recordFailures (l : Fin s.J) (v : Config (s.grid hs true l).X s.n)
    (z : letI := (D.steps true l).order; Draw (D.steps true l).data) :
    (letI := (D.steps true l).order; z.2.1.failures) ⊆
      recordFailures D l (drawRecord D l v z) := by
  let := (D.steps true l).order
  exact failures_subset_failedLabels (D.steps true l).data z.2

theorem measurable_decide_recordFailures (l : Fin s.J) (a : (s.grid hs true l).TestLabel) :
    Measurable fun y : Record D l => decide (a ∈ recordFailures D l y) := by
  have h : MeasurableSet {y : Record D l | a ∈ recordFailures D l y} := by
    let := (D.steps true l).order
    exact measurable_snd (measurableSet_mem_failedLabels (D.steps true l).data a)
  refine measurable_to_countable' fun b => ?_
  cases b
  · convert h.compl using 1
    ext y; simp
  · convert h using 1
    ext y; simp

/-- The descent samples at which every prescribed label fails in the record of one of the two
runs. -/
def recordedPrescribed (D : Chain s hs) (lo hi : Fin (s.J+1))
    (B : ∀ l : Fin s.J, Finset (s.grid hs true l).TestLabel) : Set (DescentSample D) :=
  {ω | ∀ l : StepsIn s lo hi, B l.val ⊆
    recordFailures D l.val ((firstPart D lo hi ω).2 l) ∪
      recordFailures D l.val ((secondPart D lo hi ω).2 l)}

theorem mem_recordedPrescribed (lo hi : Fin (s.J+1))
    (B : ∀ l : Fin s.J, Finset (s.grid hs true l).TestLabel) (ω : DescentSample D)
    (h : ∀ l : Fin s.J, lo ≤ l.castSucc → l.succ ≤ hi →
      letI := (D.steps true l).order
      B l ⊆ drawFailures (D.steps true l).data (ω.2 l)) :
    ω ∈ recordedPrescribed D lo hi B := by
  classical
  intro l a ha
  let := (D.steps true l.val).order
  have h' := h l.val l.2.1 l.2.2 ha
  unfold drawFailures at h'
  rcases Finset.mem_union.mp h' with h1 | h2
  · exact Finset.mem_union_left _ (failures_subset_recordFailures (D := D) l.val _ _ h1)
  · exact Finset.mem_union_right _ (failures_subset_recordFailures (D := D) l.val _ _ h2)

/-- A coupled descent gives a coupling of the records of the two runs from the level `k`, under
which the prescribed failures have the probability of `recordedPrescribed`. -/
theorem exists_record_coupling {r : Cal.Rules} (E : Cal.Reference D true)
    (P : Measure (RecordedRun D)) [IsProbabilityMeasure P] (k lo hi : Fin (s.J+1)) (hk : k ≤ lo)
    (T : Measure (Cal.Run s true)) (Q : Measure (DescentSample D)) [IsProbabilityMeasure Q]
    (hrun : Measurable (runPart D lo hi)) (hfirst : Measurable (firstPart D lo hi))
    (hsecond : Measurable (secondPart D lo hi))
    (h1 : Q.map (firstPart D lo hi) = (recordedLift E P k T).map (runPart D lo hi))
    (h2 : Q.map (secondPart D lo hi) = P.map (runPart D lo hi)) (_hr : r.Valid)
    (B : ∀ l : Fin s.J, Finset (s.grid hs true l).TestLabel)
    (hB : ∀ l : Fin s.J, ¬(lo ≤ l.castSucc ∧ l.succ ≤ hi) → B l = ∅) :
    MeasurableSet (recordedPrescribed D lo hi B) ∧
    ∃ π : Measure (RecordsFrom D k × RecordsFrom D k),
      Bg.IsCoupling ((recordedLift E P k T).map (recordsFrom D k)) (P.map (recordsFrom D k)) π ∧
      π.real {z | ∀ m : {m : Fin s.J // k ≤ m.castSucc},
          B m.val ⊆ recordFailures D m.val (z.1 m) ∪ recordFailures D m.val (z.2 m)} =
        Q.real (recordedPrescribed D lo hi B) := by
  classical
  let F := (m : StepsIn s lo hi) → (s.grid hs true m.val).TestLabel → Bool
  let φ : RunPart D lo hi → F := fun z m a => decide (a ∈ recordFailures D m.val (z.2 m))
  let ψ : RecordsFrom D k → F := fun y m a =>
    decide (a ∈ recordFailures D m.val (y ⟨m.val, hk.trans m.2.1⟩))
  have hφ : Measurable φ := Measurable.of_eval fun m => Measurable.of_eval fun a =>
    (measurable_decide_recordFailures m.val a).comp
      ((measurable_pi_apply (X := fun l : StepsIn s lo hi => Record D l.val) m).comp
        measurable_snd)
  have hψ : Measurable ψ := Measurable.of_eval fun m => Measurable.of_eval fun a =>
    (measurable_decide_recordFailures m.val a).comp (measurable_pi_apply
      (X := fun l : {l : Fin s.J // k ≤ l.castSucc} => Record D l.val) ⟨m.val, hk.trans m.2.1⟩)
  have hrec : Measurable (recordsFrom D k) := Measurable.of_eval fun m =>
    (measurable_pi_apply (X := fun l : Fin s.J => Record D l) m.val).comp measurable_snd
  have hcomp : φ ∘ runPart D lo hi = ψ ∘ recordsFrom D k := rfl
  have hmass : IsProbabilityMeasure ((recordedLift E P k T).map (recordsFrom D k)) := by
    have : IsProbabilityMeasure (Q.map (firstPart D lo hi)) :=
      (Measure.isProbabilityMeasure_map_iff hfirst.aemeasurable).mpr inferInstance
    rw [h1] at this
    refine ⟨?_⟩
    have h := this.measure_univ
    rw [Measure.map_apply hrun MeasurableSet.univ, Set.preimage_univ] at h
    rw [Measure.map_apply hrec MeasurableSet.univ, Set.preimage_univ, h]
  have : IsProbabilityMeasure (P.map (recordsFrom D k)) :=
    (Measure.isProbabilityMeasure_map_iff hrec.aemeasurable).mpr inferInstance
  let S : Set (F × F) := {u | ∀ m : StepsIn s lo hi, ∀ a ∈ B m.val,
    u.1 m a = true ∨ u.2 m a = true}
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hpair : Measurable fun ω => (φ (firstPart D lo hi ω), φ (secondPart D lo hi ω)) :=
    (hφ.comp hfirst).prodMk (hφ.comp hsecond)
  have hR : recordedPrescribed D lo hi B =
      (fun ω => (φ (firstPart D lo hi ω), φ (secondPart D lo hi ω))) ⁻¹' S := by
    ext ω
    simp only [recordedPrescribed, S, Set.mem_ofPred_eq, Set.mem_preimage, Finset.subset_iff,
      Finset.mem_union, φ, decide_eq_true_eq]
  refine ⟨hR ▸ hpair hS, ?_⟩
  let ρ := Q.map fun ω => (φ (firstPart D lo hi ω), φ (secondPart D lo hi ω))
  have hρ : Bg.IsCoupling (((recordedLift E P k T).map (recordsFrom D k)).map ψ)
      ((P.map (recordsFrom D k)).map ψ) ρ := by
    constructor
    · change (Q.map _).map Prod.fst = _
      rw [Measure.map_map measurable_fst hpair, Measure.map_map hψ hrec, ← hcomp,
        ← Measure.map_map hφ hrun, ← h1, Measure.map_map hφ hfirst]
      rfl
    · change (Q.map _).map Prod.snd = _
      rw [Measure.map_map measurable_snd hpair, Measure.map_map hψ hrec, ← hcomp,
        ← Measure.map_map hφ hrun, ← h2, Measure.map_map hφ hsecond]
      rfl
  obtain ⟨π, hπ, hπρ⟩ := TiltFiniteGlue.proof (RecordsFrom D k) (RecordsFrom D k) F F
    ((recordedLift E P k T).map (recordsFrom D k)) (P.map (recordsFrom D k)) ψ ψ hψ hψ ρ hρ
  refine ⟨π, hπ, ?_⟩
  have hz : {z : RecordsFrom D k × RecordsFrom D k | ∀ m : {m : Fin s.J // k ≤ m.castSucc},
      B m.val ⊆ recordFailures D m.val (z.1 m) ∪ recordFailures D m.val (z.2 m)} =
      Prod.map ψ ψ ⁻¹' S := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Finset.subset_iff, Finset.mem_union, ψ,
      Prod.map_fst, Prod.map_snd, decide_eq_true_eq]
    constructor
    · intro h m a ha
      exact h ⟨m.val, hk.trans m.2.1⟩ ha
    · intro h m a ha
      by_cases hm : lo ≤ m.val.castSucc ∧ m.val.succ ≤ hi
      · exact h ⟨m.val, hm⟩ a ha
      · rw [hB m.val hm] at ha
        exact absurd ha (Finset.notMem_empty a)
  rw [hR, hz, measureReal_def, measureReal_def, ← Measure.map_apply (hψ.prodMap hψ) hS, hπρ]
  exact congrArg ENNReal.toReal (Measure.map_apply hpair hS)

end SigmaModel.TiltPathTerm
