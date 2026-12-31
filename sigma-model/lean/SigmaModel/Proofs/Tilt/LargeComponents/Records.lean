module

public import SigmaModel.Defs.Tilt.Descent
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Proofs.Tilt.TiltFiniteGlue

/-!
# From a descent to couplings of records, for `TiltLargeComponents` (P2:L5695–5711)

The failed labels of the record of a draw are the failed labels of its word. A descent thus
gives a coupling of the records of the two runs from the fine level, under which the event that
a set of labels fails at one step has the probability which it has under the descent.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltLargeComponents

section Words

variable {X Y B J : Type} [DecidableEq B] [Fintype X] [Fintype Y] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J] {n : ℕ}

/-- The collection of a word records exactly its failed labels. -/
theorem failedLabels_collection {R : ℕ} [NeZero R]
    (d : Hist.StepData X Y (Site R R) J n) (g : d.Word) :
    failedLabels d g.collection = g.1.failures := by
  classical
  have hres : ∀ j, (g.restrict (Hist.neighbourhood d.rules (g.component j))).1.failures =
      g.component j := fun j => (HistoryRunLaw.failures_restrict _ _).trans
        (HistoryRunLaw.failures_inter_neighbourhood g j)
  have hsub : ∀ j, g.component j ⊆ g.1.failures := fun j k hk =>
    (HistoryRunLaw.mem_component.mp hk).1
  ext k
  unfold failedLabels Hist.members
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, -, hk⟩
    unfold Hist.Word.collection at hk
    split_ifs at hk with hc
    · have hk' : k ∈ (g.restrict (Hist.neighbourhood d.rules (g.component j))).1.failures := hk
      rw [hres] at hk'
      exact hsub j hk'
    · exact absurd hk (Finset.notMem_empty k)
  · intro hk
    have hne : (g.component k).Nonempty :=
      ⟨k, HistoryRunLaw.mem_component.mpr ⟨hk, .refl⟩⟩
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
    refine ⟨j, by rw [hcol]; rfl, ?_⟩
    rw [hcol]
    change k ∈ (g.restrict (Hist.neighbourhood d.rules (g.component j))).1.failures
    rw [hres]
    exact hkj'

/-- The event that a label is recorded as failed is measurable. -/
theorem measurableSet_mem_failedLabels {R : ℕ} [NeZero R]
    (d : Hist.StepData X Y (Site R R) J n) (a : J) :
    MeasurableSet {γ : d.Collection | a ∈ failedLabels d γ} := by
  classical
  have hw : MeasurableSet {g : d.Word | a ∈ g.1.failures} := by
    refine MovesMixture.measurableSet_sigma_iff.mpr fun s => ?_
    exact MeasurableSet.const (a ∈ s.failures)
  have h : {γ : d.Collection | a ∈ failedLabels d γ} =
      ⋃ j : J, (fun γ : d.Collection => γ j) ⁻¹' (Sum.inr '' {g : d.Word | a ∈ g.1.failures}) := by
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

theorem recordFailures_drawRecord (l : Fin s.J) (v : Config (s.grid hs true l).X s.n)
    (z : letI := (D.steps true l).order; Draw (D.steps true l).data) :
    recordFailures D l (drawRecord D l v z) =
      letI := (D.steps true l).order; z.2.1.failures := by
  let := (D.steps true l).order
  exact failedLabels_collection (D.steps true l).data z.2

theorem measurableSet_mem_recordFailures (l : Fin s.J) (a : (s.grid hs true l).TestLabel) :
    MeasurableSet {y : Record D l | a ∈ recordFailures D l y} := by
  let := (D.steps true l).order
  exact measurable_snd (measurableSet_mem_failedLabels (D.steps true l).data a)

/-- A coupled descent gives a coupling of the records of the two runs from the level `k`, which
gives to the failure of a set of labels at a step of the descent its probability under the
descent. -/
theorem exists_record_coupling (E : Cal.Reference D true)
    (P : Measure (RecordedRun D)) [IsProbabilityMeasure P] (k lo hi : Fin (s.J+1)) (hk : k ≤ lo)
    (T : Measure (Cal.Run s true)) (Q : Measure (DescentSample D)) [IsProbabilityMeasure Q]
    (hrun : Measurable (runPart D lo hi)) (hfirst : Measurable (firstPart D lo hi))
    (hsecond : Measurable (secondPart D lo hi))
    (h1 : Q.map (firstPart D lo hi) = (recordedLift E P k T).map (runPart D lo hi))
    (h2 : Q.map (secondPart D lo hi) = P.map (runPart D lo hi)) :
    ∃ π : Measure (RecordsFrom D k × RecordsFrom D k),
      Bg.IsCoupling ((recordedLift E P k T).map (recordsFrom D k)) (P.map (recordsFrom D k)) π ∧
      ∀ l : Fin s.J, lo ≤ l.castSucc → l.succ ≤ hi →
      ∀ B : Finset (s.grid hs true l).TestLabel,
        π {z | ∀ m : {m : Fin s.J // k ≤ m.castSucc},
            Function.update (β := fun m => Finset (s.grid hs true m).TestLabel)
              (fun _ => ∅) l B m.val ⊆
            recordFailures D m.val (z.1 m) ∪ recordFailures D m.val (z.2 m)} =
          Q {ω | letI := (D.steps true l).order
            B ⊆ drawFailures (D.steps true l).data (ω.2 l)} := by
  classical
  let F := (m : StepsIn s lo hi) → (s.grid hs true m.val).TestLabel → Bool
  let φ : RunPart D lo hi → F := fun z m a => decide (a ∈ recordFailures D m.val (z.2 m))
  let ψ : RecordsFrom D k → F := fun y m a =>
    decide (a ∈ recordFailures D m.val (y ⟨m.val, hk.trans m.2.1⟩))
  have hbool : ∀ (m : Fin s.J) (a : (s.grid hs true m).TestLabel),
      Measurable fun y : Record D m => decide (a ∈ recordFailures D m y) := by
    intro m a
    refine measurable_to_countable' fun b => ?_
    cases b
    · convert (measurableSet_mem_recordFailures (D := D) m a).compl using 1
      ext y; simp
    · convert measurableSet_mem_recordFailures (D := D) m a using 1
      ext y; simp
  have hφ : Measurable φ := Measurable.of_eval fun m => Measurable.of_eval fun a =>
    (hbool m.val a).comp ((measurable_pi_apply (X := fun l : StepsIn s lo hi => Record D l.val)
      m).comp measurable_snd)
  have hψ : Measurable ψ := Measurable.of_eval fun m => Measurable.of_eval fun a =>
    (hbool m.val a).comp (measurable_pi_apply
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
  let ρ := Q.map fun ω => (φ (firstPart D lo hi ω), φ (secondPart D lo hi ω))
  have hpair : Measurable fun ω => (φ (firstPart D lo hi ω), φ (secondPart D lo hi ω)) :=
    (hφ.comp hfirst).prodMk (hφ.comp hsecond)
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
  refine ⟨π, hπ, fun l hlo hhi B => ?_⟩
  let m₀ : StepsIn s lo hi := ⟨l, hlo, hhi⟩
  let S : Set (F × F) := {u | ∀ a ∈ B, u.1 m₀ a = true ∨ u.2 m₀ a = true}
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hz : {z : RecordsFrom D k × RecordsFrom D k | ∀ m : {m : Fin s.J // k ≤ m.castSucc},
      Function.update (β := fun m => Finset (s.grid hs true m).TestLabel) (fun _ => ∅) l B m.val ⊆
        recordFailures D m.val (z.1 m) ∪ recordFailures D m.val (z.2 m)} =
      Prod.map ψ ψ ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, ψ, Prod.map_fst, Prod.map_snd,
      decide_eq_true_eq, ← Finset.mem_union]
    constructor
    · intro h a ha
      have := h ⟨l, hk.trans hlo⟩
      rw [Function.update_self] at this
      exact this ha
    · rintro h ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml
        rw [Function.update_self]
        exact fun a ha => h a ha
      · rw [Function.update_of_ne hml]
        exact Finset.empty_subset _
  rw [hz, ← Measure.map_apply (hψ.prodMap hψ) hS, hπρ]
  change (Q.map _) S = _
  rw [Measure.map_apply hpair hS]
  congr 1
  ext ω
  let := (D.steps true l).order
  have e1 : recordFailures D l ((firstPart D lo hi ω).2 m₀) =
      (ω.2 l).1.1.2.1.failures := recordFailures_drawRecord l _ _
  have e2 : recordFailures D l ((secondPart D lo hi ω).2 m₀) =
      (ω.2 l).1.2.2.1.failures := recordFailures_drawRecord l _ _
  change (∀ a ∈ B, decide (a ∈ recordFailures D l ((firstPart D lo hi ω).2 m₀)) = true ∨
      decide (a ∈ recordFailures D l ((secondPart D lo hi ω).2 m₀)) = true) ↔
    B ⊆ drawFailures (D.steps true l).data (ω.2 l)
  simp only [e1, e2, decide_eq_true_eq]
  unfold drawFailures
  exact ⟨fun h a ha => Finset.mem_union.mpr (h a ha), fun h a ha => Finset.mem_union.mp (h ha)⟩

end SigmaModel.TiltLargeComponents
