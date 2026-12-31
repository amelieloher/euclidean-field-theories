module

public import SigmaModel.Defs.Tilt.Descent
public import SigmaModel.Defs.Tilt.BlockPaths
public import SigmaModel.Statements.Tilt.FailAssembly

/-!
# The gains of the two runs of a descent (for `TiltPathTerm`, P2:L5720–5726)

The product of the gains along the ordinary steps reads the fields between the two levels only.
Under the laws of `TiltDescentRuns` the moments of the gains of the first run are moments under
`U_k`, those of the second run moments under the reference.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathTerm

variable {s : Schedule} {hs : s.Valid}

/-- The product of the gains of the first run at the steps `I`, along the blocks `y`. -/
@[expose] noncomputable def firstGain {D : Chain s hs} (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (ω : DescentSample D) : ℝ≥0∞ :=
  ∏ l ∈ I, ENNReal.ofReal (gain (s.grid hs true l) φ (ω.1 l.castSucc).1 (y l.succ))

/-- The product of the gains of the second run at the steps `I`, along the blocks `y`. -/
@[expose] noncomputable def secondGain {D : Chain s hs} (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (ω : DescentSample D) : ℝ≥0∞ :=
  ∏ l ∈ I, ENNReal.ofReal (gain (s.grid hs true l) φ (ω.1 l.castSucc).2 (y l.succ))

theorem measurable_firstGain {D : Chain s hs} (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) :
    Measurable (firstGain (D := D) φ I y) := by
  refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
  exact (measurable_gain (s.grid hs true l) φ (y l.succ)).comp (measurable_fst.comp
    ((measurable_pi_apply (X := FieldPair s) l.castSucc).comp measurable_fst))

theorem measurable_secondGain {D : Chain s hs} (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) :
    Measurable (secondGain (D := D) φ I y) := by
  refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
  exact (measurable_gain (s.grid hs true l) φ (y l.succ)).comp (measurable_snd.comp
    ((measurable_pi_apply (X := FieldPair s) l.castSucc).comp measurable_fst))

private theorem ofReal_pathGain (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (z : Cal.Run s true) :
    ENNReal.ofReal (pathGain (hs := hs) φ I y z) =
      ∏ l ∈ I, ENNReal.ofReal (gain (s.grid hs true l) φ (z.v l.castSucc) (y l.succ)) :=
  ENNReal.ofReal_prod_of_nonneg fun _ _ => inv_nonneg.2 (norm_nonneg _)

private theorem measurable_ofReal_pathGain (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) :
    Measurable fun z : Cal.Run s true => ENNReal.ofReal (pathGain (hs := hs) φ I y z) := by
  simp only [ofReal_pathGain]
  refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
  exact (measurable_gain (s.grid hs true l) φ (y l.succ)).comp
    (FailAsm.measurable_v l.castSucc)

/-- The gains as a function of the part of a run between the two levels. -/
private noncomputable def partGain {D : Chain s hs} {lo hi : Fin (s.J+1)} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J))
    (hI : I ⊆ stepsIn s lo hi) (y : ∀ k : Fin (s.J+1), s.LevelSite true k)
    (w : RunPart D lo hi) : ℝ≥0∞ :=
  ∏ l : I, ENNReal.ofReal (gain (s.grid hs true l.val) φ
    (w.1 ⟨l.val.castSucc, by
      have h := (Finset.mem_filter.mp (hI l.2)).2
      exact ⟨h.1, (Fin.castSucc_lt_succ (i := l.val)).le.trans h.2⟩⟩) (y l.val.succ))

private theorem measurable_partGain {D : Chain s hs} {lo hi : Fin (s.J+1)} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J)) (hI : I ⊆ stepsIn s lo hi)
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) :
    Measurable (partGain (D := D) φ I hI y) := by
  refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
  refine (measurable_gain (s.grid hs true l.val) φ (y l.val.succ)).comp ?_
  exact (measurable_pi_apply (X := fun k : LevelsIn s lo hi => Cal.Level s true k.val) _).comp
    measurable_fst

private theorem partGain_runPart {D : Chain s hs} {lo hi : Fin (s.J+1)} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J)) (hI : I ⊆ stepsIn s lo hi)
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (z : RecordedRun D) :
    partGain φ I hI y (runPart D lo hi z) =
      ENNReal.ofReal (pathGain (hs := hs) φ I y z.1) := by
  rw [ofReal_pathGain]
  exact Finset.prod_coe_sort I fun l =>
    ENNReal.ofReal (gain (s.grid hs true l) φ (z.1.v l.castSucc) (y l.succ))

private theorem lintegral_part {D : Chain s hs} {lo hi : Fin (s.J+1)} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J)) (hI : I ⊆ stepsIn s lo hi)
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (Q : Measure (DescentSample D))
    (f : DescentSample D → RunPart D lo hi) (hf : Measurable f)
    (hrun : Measurable (runPart D lo hi)) (M : Measure (RecordedRun D))
    (h : Q.map f = M.map (runPart D lo hi)) (N : Measure (Cal.Run s true))
    (hN : M.map Prod.fst = N) (q : ℝ) :
    ∫⁻ ω, partGain φ I hI y (f ω) ^ q ∂Q =
      ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) φ I y z) ^ q ∂N := by
  have hg : Measurable fun w => partGain (D := D) φ I hI y w ^ q :=
    (measurable_partGain φ I hI y).pow_const q
  rw [← lintegral_map hg hf, h, lintegral_map hg hrun, ← hN,
    lintegral_map ((measurable_ofReal_pathGain φ I y).pow_const q) measurable_fst]
  simp only [partGain_runPart]

theorem lintegral_firstGain {D : Chain s hs} {lo hi : Fin (s.J+1)} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J)) (hI : I ⊆ stepsIn s lo hi)
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (Q : Measure (DescentSample D))
    (hf : Measurable (firstPart D lo hi)) (hrun : Measurable (runPart D lo hi))
    (M : Measure (RecordedRun D)) (h : Q.map (firstPart D lo hi) = M.map (runPart D lo hi))
    (N : Measure (Cal.Run s true)) (hN : M.map Prod.fst = N) (q : ℝ) :
    ∫⁻ ω, firstGain φ I y ω ^ q ∂Q =
      ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) φ I y z) ^ q ∂N := by
  rw [← lintegral_part φ I hI y Q _ hf hrun M h N hN q]
  refine lintegral_congr fun ω => ?_
  congr 1
  exact (Finset.prod_coe_sort I fun l =>
    ENNReal.ofReal (gain (s.grid hs true l) φ (ω.1 l.castSucc).1 (y l.succ))).symm

theorem lintegral_secondGain {D : Chain s hs} {lo hi : Fin (s.J+1)} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J)) (hI : I ⊆ stepsIn s lo hi)
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k) (Q : Measure (DescentSample D))
    (hf : Measurable (secondPart D lo hi)) (hrun : Measurable (runPart D lo hi))
    (M : Measure (RecordedRun D)) (h : Q.map (secondPart D lo hi) = M.map (runPart D lo hi))
    (N : Measure (Cal.Run s true)) (hN : M.map Prod.fst = N) (q : ℝ) :
    ∫⁻ ω, secondGain φ I y ω ^ q ∂Q =
      ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) φ I y z) ^ q ∂N := by
  rw [← lintegral_part φ I hI y Q _ hf hrun M h N hN q]
  refine lintegral_congr fun ω => ?_
  congr 1
  exact (Finset.prod_coe_sort I fun l =>
    ENNReal.ofReal (gain (s.grid hs true l) φ (ω.1 l.castSucc).2 (y l.succ))).symm

/-- The spins of the recorded lift of a tilt `T ≪ E.P` have the law `U_k`. -/
theorem recordedLift_map_fst (r : Cal.Rules) {D : Chain s hs} (E : Cal.Reference D true)
    (hE : E.Valid r) (P : Measure (RecordedRun D)) (hP : IsRecorded r E P) (k : Fin (s.J+1))
    (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P) :
    (recordedLift E P k T).map Prod.fst = E.Uk k T := by
  obtain ⟨_, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
  have hlaw := hE.2.2.2.2.2.1.2.2.1
  have hv : ∀ i : Fin (s.J+1), Measurable (Cal.Run.v (ref := true) (s := s) i) :=
    fun i => FailAsm.measurable_v i
  have hEP : E.P = E.givenV (Fin.last s.J) ∘ₘ E.P.map (Cal.Run.v (Fin.last s.J)) := by
    have h := congrArg Measure.snd (hlaw (Fin.last s.J))
    rw [Measure.snd_compProd] at h
    rw [← h, Measure.snd_map_prodMk (hv _)]
    · exact Measure.map_id.symm
    · exact measurable_id
  have hT0 : E.T0 T ≪ E.P := by
    rw [hEP]
    exact Measure.AbsolutelyContinuous.comp_right (hT.map (hv _)) _
  have hT0p : IsProbabilityMeasure (E.T0 T) := by
    have : IsProbabilityMeasure (T.map (Cal.Run.v (Fin.last s.J))) :=
      (Measure.isProbabilityMeasure_map_iff (hv _).aemeasurable).mpr inferInstance
    have := hG (Fin.last s.J)
    unfold Cal.Reference.T0 Cal.Reference.fromEnd Cal.Reference.restart
    infer_instance
  have : IsProbabilityMeasure ((E.T0 T).map (Cal.Run.v k)) :=
    (Measure.isProbabilityMeasure_map_iff (hv k).aemeasurable).mpr inferInstance
  exact FailAsm.recordedLift_fst r E hE P hP k T (hT0.map (hv k))

end SigmaModel.TiltPathTerm
