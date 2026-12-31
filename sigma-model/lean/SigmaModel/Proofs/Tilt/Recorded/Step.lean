module

public import SigmaModel.Defs.Tilt.Recorded
public import SigmaModel.Statements.Cal.Reference
import SigmaModel.Proofs.Cal.ForwardStage.HistoryJoint
import SigmaModel.Proofs.Cal.ReverseMGF.Facts
import SigmaModel.Proofs.Cal.RestrictedCoupling.NoiseObservation
import SigmaModel.Proofs.Gap.ChainReverse
import SigmaModel.Proofs.Tilt.Assembled.TiltReplay
import SigmaModel.Proofs.Tilt.Recorded.Kernels
import SigmaModel.Proofs.Tilt.Recorded.KernelOn

/-!
# The record kernels of the steps of the reference chain, for `TiltRecordedReference`
(P2:L5534–5538, L5554–5563)

At step `i` the record has the reverse joint law given the coarse field, and the law of the finished
forward draw given the fine field. The kernels of `Kernels.lean` are read at the reference chain.
The noise kernel follows `TiltDescentRecurrence.reference_noise_split`, on the whole support.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open SigmaModel.Cal SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

/-- The fine field which a record was drawn from. -/
@[expose] noncomputable def recordUndo (D : Chain s hs) (i : Fin s.J) (z : Record D i) :
    Level s true i.castSucc :=
  letI := (D.steps true i).order
  ((D.steps true i).data.weights ∅).undo z.1 z.2

theorem nonempty_sph {n : ℕ} (hn : 3 ≤ n) : Nonempty (Sph n) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩

theorem nonempty_record (D : Chain s hs) (i : Fin s.J) : Nonempty (Record D i) := by
  have := nonempty_sph (n := s.n) hs.1
  exact ⟨((fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _), fun _ => Sum.inl ())⟩

theorem measurable_recordUndo (hE : E.Valid r) (i : Fin s.J) :
    Measurable (recordUndo D i) := by
  let := (D.steps true i).order
  obtain ⟨_, _, hsteps, _⟩ := hE.1.2.2.2.2.2.2.1 true
  obtain ⟨hd, hsm, _, _, _, _⟩ := hsteps i
  have hg := (hE.1.2.2.2.2.2.2.2.2.1 true i).1
  exact (HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 (s.grid hs true i).coarse hg.1 _ _ _
    (D.steps true i).data hd hsm ∅ MeasurableSet.empty).2.2.2.1

/-- The reverse joint kernel of a step on the closed support of the coarse level. -/
theorem exists_reverse (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J) :
    letI := (D.steps true i).order
    ∃ K : Kernel (Level s true i.succ) (Record D i), IsMarkovKernel K ∧
      (∀ V ∈ levelSupport D r.t true i.succ,
        K V = (s.grid hs true i).reverseJoint r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
          ((D.laws true).centres i) ((D.steps true i).data.weights ∅) V) ∧
      (∀ V ∈ levelSupport D r.t true i.succ, ∀ᵐ z ∂K V, z.1.2 = V) ∧
      K ∘ₘ E.P.map (Run.v i.succ) = (D.steps true i).data.jointLaw := by
  let := (D.steps true i).order
  let g := s.grid hs true i
  let d := (D.steps true i).data
  let U : Config g.X s.n → ℝ := (D.laws true).U i.castSucc
  let S : Config g.Y s.n → Config g.X s.n := (D.laws true).centres i
  let := s.levelNeZero hs true i.castSucc
  let := s.levelNeZero hs true i.succ
  have he := hE
  obtain ⟨hCI, _, _, _, _, _, _, _, _, _⟩ := he
  obtain ⟨heq, _, hsteps, _⟩ := hCI.2.2.2.2.2.2.1 true
  obtain ⟨hd, hsm, hstep, _, hb, _⟩ := hsteps i
  obtain ⟨hg, _, _, _, _, _, _, _, ⟨Sstar,hS⟩, _⟩ := hCI.2.2.2.2.2.2.2.2.1 true i
  have hguard := hCI.2.2.2.2.2.2.2.2.2.2.2.1 true
  have hn := hs.1
  have hθ := heq.1.2.2.2 i.val i.isLt
  have hτ := (hguard i.succ).1.1.2.2.2.2.1
  have hker := HistoryObservationKernel.proof s.n hn r.φ hr.2.2.2.1 r.t r.Cmove r.Pmove
    r.cDrop r.cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g hg
    (hguard i.castSucc).1 (hguard i.succ).1 d hd hsm U S (s.trialRatio D.b i)
    (D.allocation true i) hθ.1 hθ.2 hstep (GapChainReverse.centres_smooth hτ hS.2.1)
  let L : Level s true i.succ → Measure (Record D i) :=
    g.reverseJoint r.φ r.t d.b U S (d.weights ∅)
  let T : Set (Level s true i.succ) := levelSupport D r.t true i.succ
  have hT : MeasurableSet T := isClosed_closure.measurableSet
  let Ch : Set (Level s true i.succ) := chart r.t.τ
  have hsub : T ⊆ Ch := CalReverseMGF.levelSupport_subset_chart i.succ (hguard i.succ).1
  have := nonempty_record D i
  obtain ⟨K, hMarkov, hK⟩ := exists_kernel_on (C := Ch) hT hsub L
    (fun B hB => hker.2.2.2.2.1 B hB) (fun V hV => (hker.2.2.1 V hV).2.2.1)
  have hnm := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm
    ∅ MeasurableSet.empty
  have : SFinite (d.weights ∅).reference := by
    have := hnm.1
    infer_instance
  have hfib : ∀ V ∈ T, ∀ᵐ z ∂K V, z.1.2 = V := by
    intro V hV
    rw [hK V hV]
    exact ae_reverseJoint_fibre (d.weights ∅) hnm.2.2.1 r.φ r.t d.b U S V
  refine ⟨K, hMarkov, fun V hV => ?_, hfib, ?_⟩
  · refine (hK V hV).trans ?_
    exact congrArg (fun b => g.reverseJoint r.φ r.t b U S (d.weights ∅) V) hb
  · have hpair := (CalForwardStage.observation_history_pair hr hE i).1
    have hco : Measurable fun z : State g.X g.Y s.n × d.Collection => z.1.2 := measurable_fst.snd
    have hmarg : d.jointLaw.map (fun z => z.1.2) = E.P.map (Run.v i.succ) := by
      have hv1 : Measurable (Run.v i.succ : Run s true → _) := CalForwardStage.measurable_v i.succ
      have hv0 : Measurable (Run.v i.castSucc : Run s true → _) :=
        CalForwardStage.measurable_v i.castSucc
      have h3 := congrArg (Measure.map Prod.snd) hpair
      have hpm : Measurable fun z : State g.X g.Y s.n × d.Collection =>
          ((d.weights ∅).undo z.1 z.2, z.1.2) := hnm.2.2.2.1.prodMk hco
      exact (Measure.map_map measurable_snd hpm).symm.trans
        (h3.trans (Measure.map_map measurable_snd (hv0.prodMk hv1)))
    have hJ := hker.2.2.2.2.2.2.1
    have hμ := hker.2.2.2.2.2.1
    have hν := hmarg.symm.trans hμ
    have hJ' : d.jointLaw = Measure.bind (E.P.map (Run.v i.succ)) L := hν ▸ hJ
    have hae : ∀ᵐ V ∂E.P.map (Run.v i.succ), K V = L V :=
      (CalForwardStage.ae_levelSupport hE i.succ).mono fun V hV => hK V hV
    exact (Measure.bind_congr_right hae).trans hJ'.symm

/-- The finished forward draw of a step on the closed support of the fine level. -/
theorem exists_forward (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J) :
    letI := (D.steps true i).order
    ∃ Q : Kernel (Level s true i.castSucc) (Record D i), IsMarkovKernel Q ∧
      (∀ v ∈ levelSupport D r.t true i.castSucc,
        Q v = (forwardDraw (D.steps true i).data r.φ r.t v).map (fun z => z.2.finish (v,z.1))) ∧
      (D.steps true i).data.jointLaw.map (fun z => (recordUndo D i z, z)) =
        E.P.map (Run.v i.castSucc) ⊗ₘ Q := by
  let := (D.steps true i).order
  let g := s.grid hs true i
  let d := (D.steps true i).data
  let U : Config g.X s.n → ℝ := (D.laws true).U i.castSucc
  let := s.levelNeZero hs true i.castSucc
  let := s.levelNeZero hs true i.succ
  have hCI := hE.1
  obtain ⟨_, _, hsteps, _⟩ := hCI.2.2.2.2.2.2.1 true
  obtain ⟨hd, hsm, hstep, _, _, _⟩ := hsteps i
  obtain ⟨hg, _⟩ := hCI.2.2.2.2.2.2.2.2.1 true i
  have hguard := (hCI.2.2.2.2.2.2.2.2.2.2.2.1 true i.castSucc).1
  have hn : 3 ≤ s.n := hs.1
  have hn0 : 0 < s.n := by omega
  -- the noise kernel, which is the noise law on the support
  let ν := fun y => CalRestrictedCoupling.siteKernel (n := s.n) g hn0 r.φ r.t d.b y
  have hν := CalRestrictedCoupling.noise_obs hd hstep hguard hn0 (D.b i.val) U
  have : ∀ y, IsMarkovKernel (ν y) := hν.markov
  let N : Kernel (Config g.X s.n) (Config g.Y s.n) := ResampleCoupled.piKernel ν
  have : IsMarkovKernel N := by dsimp only [N]; infer_instance
  let T : Set (Config g.X s.n) := levelSupport D r.t true i.castSucc
  have hT : MeasurableSet T :=
    (isClosed_closure.measurableSet : MeasurableSet (levelSupport D r.t true i.castSucc))
  have hN : ∀ v ∈ T, N v = g.noiseLaw r.φ r.t d.b v := by
    intro v hv
    have hv' := CalRestrictedCoupling.fieldSupport_subset_chart hguard hv
    have hb0 : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
    have hm : ∀ y, g.mean r.φ v y ≠ 0 := fun y =>
      norm_pos_iff.mp (lt_trans (by norm_num) (hstep.2.2.2.2.2.2.2.1 v hv' y))
    have h0 := CalRestrictedCoupling.lintegral_noiseDensity_ne_zero (g := g) hn0 r.φ hguard.1
      hb0 v hm
    rw [show N v = Measure.pi (fun y => ν y v) from ResampleCoupled.piKernel_apply ν v,
      CalRestrictedCoupling.pi_siteKernel hn0 r.φ hguard.1 hb0 v h0]
    simp only [CalRestrictedCoupling.noiseDensity_eq, Grid.noiseLaw, SigmaModel.normalize,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsup : ∀ v ∈ T, ∀ᵐ w ∂N v, (v,w) ∈ d.inputSupport := by
    intro v hv
    rw [hN v hv]
    exact ReplayAsm.noise_support hstep (D.b i.val) v hv (ReplayAsm.half_le_mean r hCI i v hv)
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  let μ : Measure (Config g.X s.n) := E.P.map (Run.v i.castSucc)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (CalForwardStage.measurable_v i.castSucc).aemeasurable).2
      inferInstance
  have hμ : ∀ᵐ v ∂μ, v ∈ T := CalForwardStage.ae_levelSupport hE i.castSucc
  have hin : d.input = μ ⊗ₘ N := by
    have hinput := (CalForwardStage.observation_history_pair hr hE i).2
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [hν.disintegration f hf, hinput]
    exact (Measure.lintegral_compProd (μ := μ) (κ := N) hf).symm
  exact exists_forward_kernel hn hg.1 hd hsm T hT N hN hsup μ hμ hin

end SigmaModel.TiltRecordedReference
