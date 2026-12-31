module

public import SigmaModel.Proofs.Cal.ForwardStage.Bind
public import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
import SigmaModel.Proofs.Gap.ChainReverse
import SigmaModel.Proofs.Gap.GradCosts

/-!
# Joint laws of the initial cutoff and changes of grid, P2:L4633–4644
The history identity from the retained reverse law identifies the input and endpoint
jointly. This identity also applies when reading the transitions of the reference experiment.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

namespace SigmaModel.CalForwardStage

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
  {E : Reference D ref} {r : Rules}

theorem initial_history_pair (hE : E.Valid r) :
    letI := s.levelNeZero hs ref 0
    letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    letI := (D.initial ref).order
    let d := (D.initial ref).data
    d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2,z.1.1)) =
      E.P.map (fun z => (z.q,z.v 0)) ∧ d.input.map Prod.fst = E.P.map Run.q := by
  let := s.levelNeZero hs ref 0
  let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
  let := (D.initial ref).order
  let d := (D.initial ref).data
  have he := hE
  obtain ⟨hCI, _, _, hM, hrev, hlaw, _, _, _, _⟩ := he
  obtain ⟨heq, hinit, _, _⟩ := hCI.2.2.2.2.2.2.1 ref
  obtain ⟨hd, hsm, hstep, hb, hZ⟩ := hinit
  have hguard := (hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref 0).1
  have hn := hs.1
  have hR := hs.2.2.2.2.2.2.2.2.1 ref 0 (Nat.zero_le _)
  have := hM.1
  have := hM.2.1
  have hker := HistoryInitialKernel.proof s.n hn r.t r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 (s.sideAt ref 0) hR hguard d hd hsm hstep
  let ν := E.P.map (Run.v 0)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_v 0).aemeasurable).2 inferInstance
  have hν' : ν = compactLaw r.t d.b (initialEnergy d.b (fun q => d.Z ∅ (spinState q))) := by
    dsimp only [ν]
    rw [hlaw.2.1 0, LawData.LevelLaw]
    change compactLaw r.t (D.b 0) ((D.laws ref).U 0) = _
    rw [heq.1.2.1, ← hb]
    exact Gap.compactLaw_congr (fun q hq => by rw [(heq.2.1 q hq).2, hZ, hb])
  let L := fun q => (d.weights ∅).joint (spinState q)
  have hnorm := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 (s.sideAt ref 0) hR _ _ _ d hd hsm
    ∅ MeasurableSet.empty
  have := hnorm.1
  have hmeas : Measurable L :=
    (HistEndKernels.measurable_joint _ hnorm.2.2.1).comp GapChainReverse.measurable_spinState
  have hfst : Measurable (fun z : State (s.LevelSite ref 0) Empty s.n × d.Collection => z.1.1) :=
    measurable_fst.fst
  have hq : Measurable (fun z : State (s.LevelSite ref 0) Empty s.n × d.Collection =>
      (d.weights ∅).undo z.1 z.2) := hnorm.2.2.2.1
  have hJ : d.jointLaw = ν.bind L := hν' ▸ hker.2.2.2.1
  have hpair : d.jointLaw.map (fun z => (z.1.1,(d.weights ∅).undo z.1 z.2)) =
      ν ⊗ₘ E.reverse.initial := by
    rw [hJ]
    apply map_bind_pair hmeas.aemeasurable hfst hq
    filter_upwards [ae_levelSupport hE 0] with q hq'
    have hprod : Measurable (fun γ : d.Collection => (spinState q,γ)) :=
      measurable_const.prodMk measurable_id
    refine ⟨?_, ?_⟩
    · have hm := measurableSet_eq_fun hfst (measurable_const (a := q))
      exact (ae_map_iff hprod.aemeasurable hm).mpr (Filter.Eventually.of_forall fun _ => rfl)
    · change (((d.weights ∅).law (spinState q)).map (fun γ => (spinState q,γ))).map
        (fun z => (d.weights ∅).undo z.1 z.2) = E.reverse.initial q
      rw [Measure.map_map hq hprod, hrev.1 q hq']
      rfl
  refine ⟨?_, hker.1.trans ?_⟩
  · rw [← show (d.jointLaw.map (fun z => (z.1.1,(d.weights ∅).undo z.1 z.2))).map Prod.swap =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2,z.1.1)) from
        Measure.map_map measurable_swap (hfst.prodMk hq), hpair, ← reference_initial_reverse hE,
      Measure.map_map measurable_swap ((measurable_v 0).prodMk measurable_q)]
    rfl
  · rw [hb, hlaw.1]


private theorem observation_fibre {g : Grid} {n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (h : HistoryWeights (State g.X g.Y n) Γ (Config g.X n)) [SFinite h.reference]
    (hw : Measurable (Function.uncurry h.weight)) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (V : Config g.Y n) :
    ∀ᵐ z ∂g.reverseJoint φ t b U S h V, z.1.2 = V := by
  unfold Grid.reverseJoint
  apply ae_map_bind_fibre _ ((HistoryObservationKernel.measurable_joint h hw).comp
    measurable_prodMk_right).aemeasurable (fun z => z.1.2) measurable_fst.snd V
  apply Filter.Eventually.of_forall
  intro q
  change ∀ᵐ z ∂(h.law (q,V)).map (fun γ => ((q,V),γ)), z.1.2 = V
  have hm : MeasurableSet {z : State g.X g.Y n × Γ | z.1.2 = V} :=
    measurableSet_eq_fun measurable_fst.snd measurable_const
  exact (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable hm).mpr
    (Filter.Eventually.of_forall fun _ => rfl)

theorem observation_history_pair (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J) :
    letI := (D.steps ref i).order
    let d := (D.steps ref i).data
    d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2,z.1.2)) =
      E.P.map (fun z => (z.v i.castSucc,z.v i.succ)) ∧
    d.input.map Prod.fst = E.P.map (Run.v i.castSucc) := by
  let := (D.steps ref i).order
  let g := s.grid hs ref i
  let d := (D.steps ref i).data
  let U := (D.laws ref).U i.castSucc
  let S := (D.laws ref).centres i
  let θ := s.trialRatio D.b i
  let := s.levelNeZero hs ref i.castSucc
  let := s.levelNeZero hs ref i.succ
  let Q : Measure (Config g.Y s.n) := E.P.map (Run.v i.succ)
  have he := hE
  obtain ⟨hCI, _, _, hM, hrev, hlaw, _, _, _, _⟩ := he
  obtain ⟨heq, _, hsteps, _⟩ := hCI.2.2.2.2.2.2.1 ref
  obtain ⟨hd, hsm, hstep, _, hb, hZ⟩ := hsteps i
  obtain ⟨hg, _, _, _, _, _, _, _, ⟨Sstar,hS⟩, _⟩ := hCI.2.2.2.2.2.2.2.2.1 ref i
  have hguard := hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref
  have hn := hs.1
  have hθ := heq.1.2.2.2 i.val i.isLt
  have hτ := (hguard i.succ).1.1.2.2.2.2.1
  have hker := HistoryObservationKernel.proof s.n hn r.φ hr.2.2.2.1 r.t r.Cmove r.Pmove
    r.cDrop r.cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g hg
    (hguard i.castSucc).1 (hguard i.succ).1 d hd hsm U S θ (D.allocation ref i) hθ.1 hθ.2
    hstep (GapChainReverse.centres_smooth hτ hS.2.1)
  have : IsProbabilityMeasure E.P := hM.1
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_v i.succ).aemeasurable).2 inferInstance
  let K : Kernel (Config g.Y s.n) (Config g.X s.n) := E.reverse.steps i
  have : IsMarkovKernel K := hM.2.2.2.1 i
  let W := g.nextEnergy r.φ r.t d.b (d.b * θ) U S (d.Z ∅)
  have hb' : d.b * θ = D.b (i.val + 1 : ℕ) := by
    have hb0 : D.b i.val ≠ 0 := (heq.1.2.2.1 i.val i.isLt.le).ne'
    dsimp only [θ, Schedule.trialRatio]
    rw [show d.b = D.b i.val from hb]
    field_simp
    push_cast
    rfl
  have hQ : Q = compactLaw r.t (d.b * θ) W := by
    have hQl : Q = compactLaw r.t (D.b (i.val + 1 : ℕ))
        (show Config g.Y s.n → ℝ from (D.laws ref).U i.succ) := hlaw.2.1 i.succ
    rw [hQl, hb']
    apply Gap.compactLaw_congr
    intro V hV
    have hu : (D.laws ref).U i.succ V =
        g.nextEnergy r.φ r.t (D.b i.val) (D.b (i.val + 1 : ℕ)) U S ((D.laws ref).Zstep i) V := by
      simpa only [Nat.cast_add, Nat.cast_one] using (heq.2.2 i V hV).2
    change (D.laws ref).U i.succ V = _
    rw [hu]
    dsimp only [W]
    rw [hb', ← hZ, hb]
  have hin : d.input.map Prod.fst = E.P.map (Run.v i.castSucc) := by
    have h := hker.1
    change d.input.map Prod.fst = compactLaw r.t d.b U at h
    have hU : compactLaw r.t (D.b i.val) U = E.P.map (Run.v i.castSucc) :=
      (hlaw.2.1 i.castSucc).symm
    have hB : compactLaw r.t d.b U = compactLaw r.t (D.b i.val) U :=
      congrArg (fun b => compactLaw r.t b U) hb
    exact h.trans (hB.trans hU)
  let L := g.reverseJoint r.φ r.t d.b U S (d.weights ∅)
  have hnorm := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm ∅ MeasurableSet.empty
  have := hnorm.1
  have hL : AEMeasurable L Q := by
    have hQae : ∀ᵐ q ∂Q, q ∈ chart r.t.τ := hQ ▸ Gap.compactLaw_chart W
    have hm (A) (hA : MeasurableSet A) :
        Measurable (fun x : (chart r.t.τ : Set (Config g.Y s.n)) => L x A) :=
      hker.2.2.2.2.1 A hA
    have hmeas := Measure.measurable_of_measurable_coe _ hm
    have h' := aemeasurable_restrict_of_measurable_subtype
      (CompactLaws.isOpen_chart r.t.τ).measurableSet (μ := Q) hmeas
    rwa [Measure.restrict_eq_self_of_ae_mem hQae] at h'
  have hJ : d.jointLaw = Q.bind L := hQ ▸ hker.2.2.2.2.2.2.1
  have hq : Measurable (fun z : State g.X g.Y s.n × d.Collection => (d.weights ∅).undo z.1 z.2) :=
    hnorm.2.2.2.1
  have hv : Measurable (fun z : State g.X g.Y s.n × d.Collection => z.1.2) :=
    measurable_fst.snd
  have hpair : d.jointLaw.map (fun z => (z.1.2,(d.weights ∅).undo z.1 z.2)) = Q ⊗ₘ K := by
    rw [hJ]
    apply map_bind_pair hL hv hq
    filter_upwards [ae_levelSupport hE i.succ] with V hV
    refine ⟨observation_fibre _ hnorm.2.2.1 _ _ _ _ _ _, ?_⟩
    change (L V).map _ = E.reverse.steps i V
    have hrv := hrev.2.1 i V hV
    change _ = (g.reverseJoint r.φ r.t (D.b i.val) U S (d.weights ∅) V).map _ at hrv
    rw [hrv]
    dsimp only [L]
    rw [show d.b = D.b i.val from hb]
  have hmarg : K ∘ₘ Q = E.P.map (Run.v i.castSucc) := by
    rw [← Measure.snd_compProd, ← hpair]
    change (d.jointLaw.map (fun z => (z.1.2,(d.weights ∅).undo z.1 z.2))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hv.prodMk hq), ← hin]
    have hj := (HistoryJointLaw.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
      hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm).2.2.1
    rw [← hj, Measure.map_map measurable_fst
      (HistorySiteOmission.measurable_collection_undo hd.normalized)]
    rfl
  have her : E.P.map (fun z => (z.v i.succ,z.v i.castSucc)) = Q ⊗ₘ K :=
    reference_step_reverse hE i hmarg
  refine ⟨?_, hin⟩
  have hswap : (d.jointLaw.map (fun z => (z.1.2,(d.weights ∅).undo z.1 z.2))).map Prod.swap =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2,z.1.2)) :=
    Measure.map_map measurable_swap (hv.prodMk hq)
  rw [← hswap, hpair, ← her]
  exact Measure.map_map measurable_swap ((measurable_v i.succ).prodMk (measurable_v i.castSucc))

end SigmaModel.CalForwardStage


