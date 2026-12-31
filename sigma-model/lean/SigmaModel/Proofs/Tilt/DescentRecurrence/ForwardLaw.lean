module

public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Proofs.Cal.ForwardStage.HistoryJoint
public import SigmaModel.Proofs.Cal.RestrictedCoupling.NoiseObservation
public import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
public import SigmaModel.Proofs.Tilt.DescentRecurrence.DensitySections

/-!
# Reference marginals for `TiltDescentRecurrence` (P2:L5668–5693)

The full forward draw at a reference input has the reference law at the next level.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Hist SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltDescentRecurrence

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

private theorem runLaw_output (hr : r.Valid) (hE : E.Valid r) (l : Fin s.J) :
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    (d.runLaw ∅).map (fun z => (runState z.1 z.2.attempts).2) =
      E.P.map (Cal.Run.v l.succ) := by
  let g := s.grid hs true l
  let := (D.steps true l).order
  let d := (D.steps true l).data
  obtain ⟨_, _, hsteps, _⟩ := hE.1.2.2.2.2.2.2.1 true
  obtain ⟨hd, hsm, _, _, _, _⟩ := hsteps l
  have hlegal := (hE.1.2.2.2.2.2.2.2.2.1 true l).1
  have hfinish := HistoryRunLaw.measurable_finish (d := d) hd.normalized
  have hjoint := (HistoryJointLaw.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hlegal.1 _ _ _ d hd hsm).1
  have hUndo : Measurable (fun z : State g.X g.Y s.n × d.Collection =>
      (d.weights ∅).undo z.1 z.2) :=
    (HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
      hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hlegal.1 _ _ _ d hd hsm
      ∅ MeasurableSet.empty).2.2.2.1
  have hpair := (CalForwardStage.observation_history_pair hr hE l).1
  calc
    _ = d.jointLaw.map (fun z => z.1.2) := by
      rw [← hjoint, Measure.map_map measurable_fst.snd hfinish]
      rfl
    _ = (d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z.1.2))).map Prod.snd :=
      (Measure.map_map measurable_snd (hUndo.prodMk measurable_fst.snd)).symm
    _ = _ := by
      have hprojected := congrArg (Measure.map Prod.snd) hpair
      exact hprojected.trans (Measure.map_map measurable_snd
        ((CalForwardStage.measurable_v l.castSucc).prodMk (CalForwardStage.measurable_v l.succ)))

private theorem reference_noise_split (hr : r.Valid) (hE : E.Valid r) (l : Fin s.J) :
    let g := s.grid hs true l
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    let μ : Measure (Config g.X s.n) := E.P.map (Cal.Run.v l.castSucc)
    ∃ N : Kernel (Config g.X s.n) (Config g.Y s.n), IsMarkovKernel N ∧
      d.input = μ ⊗ₘ N ∧ ∀ᵐ v ∂μ, N v = g.noiseLaw r.φ r.t d.b v := by
  let g := s.grid hs true l
  let := (D.steps true l).order
  let d := (D.steps true l).data
  let μ : Measure (Config g.X s.n) := E.P.map (Cal.Run.v l.castSucc)
  have hn : 0 < s.n := by have := hs.1; omega
  have := s.levelNeZero hs true l.castSucc
  obtain ⟨_, _, hsteps, _⟩ := hE.1.2.2.2.2.2.2.1 true
  obtain ⟨hd, _, hstep, _, _, _⟩ := hsteps l
  have hg := (hE.1.2.2.2.2.2.2.2.2.2.2.2.1 true l.castSucc).1
  let ν := fun y => CalRestrictedCoupling.siteKernel (n := s.n) g hn r.φ r.t d.b y
  have hν := CalRestrictedCoupling.noise_obs hd hstep hg hn (D.b l.val)
    ((D.laws true).U l.castSucc)
  have : ∀ y, IsMarkovKernel (ν y) := hν.markov
  let N := ResampleCoupled.piKernel ν
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (CalForwardStage.measurable_v _).aemeasurable).mpr
      inferInstance
  refine ⟨N, inferInstance, ?_, ?_⟩
  · have hinput := (CalForwardStage.observation_history_pair hr hE l).2
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [hν.disintegration f hf, hinput]
    exact (Measure.lintegral_compProd (μ := μ) (κ := N) hf).symm
  · filter_upwards [CalForwardStage.ae_levelSupport hE l.castSucc] with v hv
    have hv' := CalRestrictedCoupling.fieldSupport_subset_chart hg hv
    have hb : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
    have hm : ∀ y, g.mean r.φ v y ≠ 0 := fun y =>
      norm_pos_iff.mp (lt_trans (by norm_num) (hstep.2.2.2.2.2.2.2.1 v hv' y))
    have h0 := CalRestrictedCoupling.lintegral_noiseDensity_ne_zero hn r.φ hg.1 hb v hm
    rw [show N v = Measure.pi (fun y => ν y v) from ResampleCoupled.piKernel_apply ν v,
      CalRestrictedCoupling.pi_siteKernel hn r.φ hg.1 hb v h0]
    simp only [CalRestrictedCoupling.noiseDensity_eq, Grid.noiseLaw, SigmaModel.normalize,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, d]

/-- A measurable event of full measure at the next reference level holds for the
output of a forward draw at almost every reference input. -/
theorem reference_ae_forward (hr : r.Valid) (hE : E.Valid r) (l : Fin s.J)
    {A : Set (Cal.Level s true l.succ)} (hA : MeasurableSet A)
    (h : ∀ᵐ V ∂E.P.map (Cal.Run.v l.succ), V ∈ A) :
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    ∀ᵐ v ∂E.P.map (Cal.Run.v l.castSucc), ∀ᵐ z ∂forwardDraw d r.φ r.t v,
      (runState (v, z.1) z.2.attempts).2 ∈ A := by
  let g := s.grid hs true l
  let := (D.steps true l).order
  let d := (D.steps true l).data
  obtain ⟨_, _, hsteps, _⟩ := hE.1.2.2.2.2.2.2.1 true
  have hn := (hsteps l).1.normalized
  obtain ⟨N, hN, hinput, hae⟩ := reference_noise_split hr hE l
  let μ : Measure (Config g.X s.n) := E.P.map (Cal.Run.v l.castSucc)
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (CalForwardStage.measurable_v _).aemeasurable).mpr
      inferInstance
  let ν := wordReference.restrict {z : d.Word | z.Valid ∧ z.1.1 = Finset.univ}
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) :=
    ReplayAsm.sFinite_wordReference (d := d) hn
  have : SFinite ν := by dsimp only [ν]; infer_instance
  let out := fun z : State g.X g.Y s.n × d.Word => (runState z.1 z.2.attempts).2
  have hout : Measurable out :=
    measurable_snd.comp (ReplayAsm.measurable_runState_word (d := d) hn)
  have hrun : ∀ᵐ z ∂d.runLaw ∅, out z ∈ A :=
    (ae_map_iff hout.aemeasurable hA).mp (runLaw_output hr hE l ▸ h)
  let f := fun z : State g.X g.Y s.n × d.Word => ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2)
  change ∀ᵐ z ∂(d.input.prod ν).withDensity f, out z ∈ A at hrun
  have hinput' : d.input = μ ⊗ₘ N := hinput
  rw [hinput'] at hrun
  have hsections := ae_sections_withDensity
    (ReplayAsm.measurable_forwardDensity (d := d) hn ∅) (hout hA) hrun
  refine (hae.and hsections).mono ?_
  intro v ⟨hv, hv'⟩
  let Good (L : Measure (Config g.Y s.n)) : Prop :=
    ∀ᵐ z ∂(L.prod ν).withDensity (fun z => f ((v, z.1), z.2)), out ((v, z.1), z.2) ∈ A
  exact (congrArg Good hv).mp hv'

end SigmaModel.TiltDescentRecurrence
