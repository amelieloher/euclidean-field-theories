module

public import SigmaModel.Proofs.Cal.ForwardStage.HistoryJoint
public import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# The forward draw of a step keeps the reference law (P2:L5624, L5668–5677)
For `TiltMarginChain`: the output of the forward draw, started from the law of the reference
fields at one level, is absolutely continuous with respect to the law of the reference fields at
the next level. So both runs of a descent stay in the support of the level.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltMarginChain

section grid

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]

/-- A null set of the outputs of the run law is a null set of the forward draw, for almost
every fine field of the input law. -/
theorem forwardDraw_null_of_run {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ}
    {t : Tests} (hn : 0 < n) (hr : ∀ j, (d.rules j).Normalized)
    (hint : Integrable d.inWeight d.area)
    (hchart : d.chart = {r | r.1 ∈ chart t.τ})
    (hfine : ∀ x, ∀ r ∈ d.chart, d.cutoff (Sum.inl x) r = t.χ r.1 x)
    (hobs : ∀ y, ∀ r ∈ d.chart, d.cutoff (Sum.inr y) r =
      t.noiseCut.f (g.noiseChord φ r.1 r.2 y))
    (μ : Measure (Config g.X n)) (hin : d.input.map Prod.fst = μ)
    (hμ : μ ≪ productUnif g.X n)
    (N : Set (Config g.Y n)) (hN : MeasurableSet N)
    (hrun : d.runLaw ∅ {z | (runState z.1 z.2.attempts).2 ∈ N} = 0) :
    ∀ᵐ v ∂μ, forwardDraw d φ t v
      {z : Config g.Y n × d.Word | (runState (v,z.1) z.2.attempts).2 ∈ N} = 0 := by
  have : NeZero g.fine := g.fine_pos
  have : NeZero g.coarse := g.coarse_pos
  have hsph : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have hPX : IsProbabilityMeasure (productUnif g.X n) := by unfold productUnif; infer_instance
  have hPY : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  have := ReplayAsm.sFinite_wordReference (d := d) hr
  let A : Set (State g.X g.Y n × d.Word) := {z | (runState z.1 z.2.attempts).2 ∈ N}
  have hA : MeasurableSet A :=
    (ReplayAsm.measurable_runState_word (d := d) hr).snd hN
  have hf := ReplayAsm.measurable_forwardDensity (d := d) hr ∅
  let ρ : Measure d.Word := wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ}
  let G : State g.X g.Y n → ℝ≥0∞ := fun q => wordDraw d q {h | (q,h) ∈ A}
  have hG : Measurable G := ReplayAsm.measurable_section ρ hf A hA
  have : SFinite d.input := by
    unfold StepData.input normalize StepData.area
    infer_instance
  have hGin : ∀ᵐ q ∂d.input, G q = 0 := by
    have h : d.runLaw ∅ A = ∫⁻ q, G q ∂d.input := by
      unfold StepData.runLaw StepData.restrictedRunLaw
      exact ReplayAsm.prod_section d.input ρ hf A hA
    rw [show d.runLaw ∅ A = 0 from hrun] at h
    exact (lintegral_eq_zero_iff hG).mp h.symm
  have hwm : AEMeasurable (fun q => ENNReal.ofReal (d.inWeight q)) d.area :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let ν := d.area.withDensity fun q => ENNReal.ofReal (d.inWeight q)
  have hν : ν Set.univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint.lintegral_lt_top.ne
  have hac : ν ≪ d.input :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hν)
  have hac' : d.input ≪ ν := Measure.smul_absolutelyContinuous
  have hGa : ∀ᵐ q ∂d.area, ENNReal.ofReal (d.inWeight q) ≠ 0 → G q = 0 :=
    (ae_withDensity_iff' hwm).mp (hac.ae_le hGin)
  have hpos : ∀ᵐ q ∂d.input, ENNReal.ofReal (d.inWeight q) ≠ 0 :=
    hac'.ae_le ((ae_withDensity_iff' hwm).mpr (Filter.Eventually.of_forall fun _ h => h))
  have hgood : ∀ᵐ v ∂μ, v ∈ chart t.τ ∧ ∀ x, 0 < t.χ v x := by
    have hS : MeasurableSet {v : Config g.X n | v ∈ chart t.τ ∧ ∀ x, 0 < t.χ v x} := by
      refine MeasurableSet.inter (CompactLaws.isOpen_chart t.τ).measurableSet ?_
      have : {v : Config g.X n | ∀ x, 0 < t.χ v x} = ⋂ x, {v | 0 < t.χ v x} := by
        ext; simp
      change MeasurableSet {v : Config g.X n | ∀ x, 0 < t.χ v x}
      rw [this]
      exact MeasurableSet.iInter fun x =>
        measurableSet_lt measurable_const (HistoryTerminalData.continuous_chi t x).measurable
    rw [← hin]
    refine (ae_map_iff measurable_fst.aemeasurable hS).mpr (hpos.mono fun q hq => ?_)
    unfold StepData.inWeight at hq
    split_ifs at hq with hq'
    · have hc : q.1 ∈ chart t.τ := by rw [hchart] at hq'; exact hq'
      refine ⟨hc, fun x => ?_⟩
      have h1 : ∏ z, d.cutoff z q ≠ 0 := fun h => hq (by rw [h, mul_zero, ENNReal.ofReal_zero])
      have h2 := Finset.prod_ne_zero_iff.mp h1 (Sum.inl x) (Finset.mem_univ _)
      rw [hfine x q hq'] at h2
      exact lt_of_le_of_ne (t.cut.bounds _).1 h2.symm
    · exact absurd ENNReal.ofReal_zero hq
  have hfub : ∀ᵐ v ∂productUnif g.X n, ∀ᵐ w ∂productUnif g.Y n,
      ENNReal.ofReal (d.inWeight (v,w)) ≠ 0 → G (v,w) = 0 :=
    Measure.ae_ae_of_ae_prod (μ := productUnif g.X n) (ν := productUnif g.Y n) hGa
  filter_upwards [hgood, hμ.ae_le hfub] with v hv hvG
  have : SFinite (g.noiseLaw φ t d.b v) := by
    unfold Grid.noiseLaw normalize
    infer_instance
  have hwv : Measurable fun w : Config g.Y n => g.noiseWeight φ t d.b v w := by
    have h0 := HistoryObservationKernel.measurable_noiseWeight g φ t d.b (n := n)
    have hq : Measurable fun w : Config g.Y n => ((v,w) : Config g.X n × Config g.Y n) :=
      measurable_const.prodMk measurable_id
    have h' := Measurable.comp h0 hq
    exact h'
  have hcut : ∀ᵐ w ∂g.noiseLaw φ t d.b v, ∀ y, 0 < t.noiseCut.f (g.noiseChord φ v w y) :=
    ReplayAsm.ae_noise hwv fun _ h => h
  have hnac : g.noiseLaw φ t d.b v ≪ productUnif g.Y n := by
    unfold Grid.noiseLaw normalize
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hcw : 0 < compactWeight t d.b (fun _ : Config g.X n => 0) v := by
    unfold compactWeight
    rw [ite_eq_left hv.1]
    exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun x _ => hv.2 x)
  have hz : ∀ᵐ w ∂g.noiseLaw φ t d.b v, G (v,w) = 0 := by
    filter_upwards [hcut, hnac.ae_le hvG] with w hw hwG
    exact hwG (ENNReal.ofReal_pos.mpr
      (ReplayAsm.inWeight_pos hchart hfine hobs d.b v w hcw hw)).ne'
  have hsec : Measurable fun z : Config g.Y n × d.Word =>
      (((v,z.1),z.2) : State g.X g.Y n × d.Word) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hB : MeasurableSet {z : Config g.Y n × d.Word | (runState (v,z.1) z.2.attempts).2 ∈ N} :=
    hsec hA
  rw [ReplayAsm.forwardDraw_apply hr φ t v _ hB]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hz] with w hw
  exact hw

/-- The run law misses a set of outputs which the law of the output fields misses. -/
theorem run_null {d : StepData g.X g.Y g.Y g.TestLabel n} [NeZero g.coarse] {C c₀ cPath : ℝ}
    {P : ℕ} (hn : 3 ≤ n) (hg : 3 ≤ g.coarse) (hd : RuleProperties d C P c₀ cPath)
    (hsm : RuleSmooth d C P) (N : Set (Config g.Y n)) (hN : MeasurableSet N)
    (h0 : d.jointLaw.map (fun z => z.1.2) N = 0) :
    d.runLaw ∅ {z | (runState z.1 z.2.attempts).2 ∈ N} = 0 := by
  have hj := (HistoryJointLaw.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 g.coarse hg _ _ _ d hd hsm).1
  have hco : Measurable fun z : State g.X g.Y n × d.Collection => z.1.2 := measurable_fst.snd
  have hfin := HistoryRunLaw.measurable_finish (d := d) hd.normalized
  rw [Measure.map_apply hco hN, ← hj, Measure.map_apply hfin (hco hN)] at h0
  exact h0

end grid

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- A null set of the coarse reference law is missed, for almost every fine reference field, by
the output of the forward draw. -/
theorem forward_null (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J)
    (N : Set (Config (s.grid hs true i).Y s.n)) (hN : MeasurableSet N)
    (h0 : @Measure.map (Run s true) (Config (s.grid hs true i).Y s.n) _ _
      (Run.v i.succ) E.P N = 0) :
    letI := (D.steps true i).order
    ∀ᵐ v : Config (s.grid hs true i).X s.n
        ∂@Measure.map (Run s true) (Config (s.grid hs true i).X s.n) _ _
          (Run.v i.castSucc) E.P,
      forwardDraw (D.steps true i).data r.φ r.t v
        {z : Config (s.grid hs true i).Y s.n × (D.steps true i).data.Word |
          (runState (v,z.1) z.2.attempts).2 ∈ N} = 0 := by
  let := (D.steps true i).order
  have := s.levelNeZero hs true i.castSucc
  have := s.levelNeZero hs true i.succ
  have he := hE
  obtain ⟨hCI, -⟩ := he
  obtain ⟨-, -, hsteps, -⟩ := hCI.2.2.2.2.2.2.1 true
  obtain ⟨hd, hsm, hstep, -, -, -⟩ := hsteps i
  obtain ⟨hg, -⟩ := hCI.2.2.2.2.2.2.2.2.1 true i
  have hn : 3 ≤ s.n := hs.1
  have : NeZero (s.grid hs true i).coarse := (s.grid hs true i).coarse_pos
  have hnorm := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 (s.grid hs true i).coarse hg.1 _ _ _
    (D.steps true i).data hd hsm ∅ MeasurableSet.empty
  have hpair := CalForwardStage.observation_history_pair hr hE i
  have hco : Measurable fun z : State (s.grid hs true i).X (s.grid hs true i).Y s.n ×
      (D.steps true i).data.Collection => z.1.2 := measurable_fst.snd
  have hlaw : (D.steps true i).data.jointLaw.map (fun z => z.1.2) =
      @Measure.map (Run s true) (Config (s.grid hs true i).Y s.n) _ _ (Run.v i.succ) E.P := by
    have hv1 : Measurable (Run.v i.succ : Run s true → _) := CalForwardStage.measurable_v i.succ
    have hv0 : Measurable (Run.v i.castSucc : Run s true → _) :=
      CalForwardStage.measurable_v i.castSucc
    have h3 := congrArg (Measure.map Prod.snd) hpair.1
    have hpm : Measurable fun z : State (s.grid hs true i).X (s.grid hs true i).Y s.n ×
        (D.steps true i).data.Collection =>
        (((D.steps true i).data.weights ∅).undo z.1 z.2, z.1.2) := hnorm.2.2.2.1.prodMk hco
    exact (Measure.map_map measurable_snd hpm).symm.trans
      (h3.trans (Measure.map_map measurable_snd (hv0.prodMk hv1)))
  have hrun := run_null hn hg.1 hd hsm N hN (by rw [hlaw]; exact h0)
  have hcompact := hE.2.2.2.2.2.1.2.1 i.castSucc
  have hμ : @Measure.map (Run s true) (Config (s.grid hs true i).X s.n) _ _
      (Run.v i.castSucc) E.P ≪ productUnif (s.grid hs true i).X s.n := by
    change E.P.map (Run.v i.castSucc) ≪ _
    rw [hcompact]
    exact withDensity_absolutelyContinuous _ _
  exact forwardDraw_null_of_run (by omega) hd.normalized hd.normalizer.1 hstep.2.2.2.1
    hstep.2.2.2.2.2.2.2.2.1 hstep.2.2.2.2.2.2.2.2.2.1 _ hpair.2 hμ N hN hrun

end SigmaModel.TiltMarginChain
