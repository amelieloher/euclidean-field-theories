module

public import SigmaModel.Statements.Cal.ReferenceSteps
public import SigmaModel.Proofs.Cal.ReferenceSpine.Run
public import SigmaModel.Proofs.Cal.ReferenceSpine.Support
public import SigmaModel.Proofs.Lift.ResampleCoupled.ProductKernel
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Gap.ChainReverse
public import SigmaModel.Proofs.Gap.GradCosts

/-!
# `CalReferenceSpine` (P2:L4546–4552, L4654)

The reverse kernels of the chain are the history formulas on the chart; the reverse terminal
kernel is the appended one of the last level. The histories give the invariance of the compact
level laws under these kernels. The run, its conditional laws given a level and the joint law
with the vertex draws then come from the generic reverse run of `Run.lean`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReferenceSpine

open Compact Stiff Cal Hist HistEndKernels

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The initial reverse kernel, with the law of the first level and its image. -/
private theorem initial_kernel (hD : r.ChainInput D) (ref : Bool) :
    ∃ K : Kernel (Level s ref 0) (Level s ref 0), IsMarkovKernel K ∧
      (letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
       letI := s.levelNeZero hs ref 0
       letI := (D.initial ref).order
       ∀ q : Level s ref 0, q ∈ (chart r.t.τ : Set (Config (s.LevelSite ref 0) s.n)) →
         K q = ((D.initial ref).data.weights ∅).reverse (spinState q)) ∧
      IsProbabilityMeasure ((D.laws ref).LevelLaw r.t D.b 0) ∧
      (letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
       K ∘ₘ (D.laws ref).LevelLaw r.t D.b 0 =
        torusLaw s.β (s.sideAt ref 0) (s.sideAt ref 0) s.n) := by
  let := s.levelNeZero hs ref 0
  let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
  let := (D.initial ref).order
  let d := (D.initial ref).data
  obtain ⟨heq, hinit, _, _⟩ := hD.2.2.2.2.2.2.1 ref
  obtain ⟨hd, hsm, hstep, hb, hZ⟩ := hinit
  have hguard := (hD.2.2.2.2.2.2.2.2.2.2.2.1 ref 0).1
  have hn := hs.1
  have hR := hs.2.2.2.2.2.2.2.2.1 ref 0 (Nat.zero_le _)
  obtain ⟨K', hK', hrev'⟩ := GapChainReverse.exists_endpoint HistoryNormalisation.proof
    (n := s.n) (R := s.sideAt ref 0) hn hR d hd hsm r.t.τ fun q _ => by
      rw [hstep.2.2.1]
      exact Set.mem_univ _
  let K : Kernel (Level s ref 0) (Level s ref 0) := K'
  have hK : IsMarkovKernel K := hK'
  have hrev : ∀ q : Level s ref 0, q ∈ (chart r.t.τ : Set (Config (s.LevelSite ref 0) s.n)) →
      K q = (d.weights ∅).reverse (spinState q) := hrev'
  have hker := HistoryInitialKernel.proof s.n hn r.t r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 (s.sideAt ref 0) hR hguard d hd hsm hstep
  let μ : Measure (Level s ref 0) := (D.laws ref).LevelLaw r.t D.b 0
  have hμ : μ = compactLaw r.t d.b
      (initialEnergy d.b (fun q => d.Z ∅ (spinState q))) := by
    change compactLaw r.t (D.b 0) ((D.laws ref).U 0) = _
    rw [heq.1.2.1, ← hb]
    exact Gap.compactLaw_congr (fun q hq => by rw [(heq.2.1 q hq).2, hZ, hb])
  have hnorm := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 (s.sideAt ref 0) hR _ _ _ d hd hsm
    ∅ MeasurableSet.empty
  have := hnorm.1
  let L := fun q : Level s ref 0 => (d.weights ∅).joint (spinState q)
  have hL : Measurable L :=
    (HistEndKernels.measurable_joint _ hnorm.2.2.1).comp GapChainReverse.measurable_spinState
  have hJ : d.jointLaw = μ.bind L := hμ ▸ hker.2.2.2.1
  have hrun := HistoryRunLaw.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 (s.sideAt ref 0) hR _ _ _ d hd hsm ∅
  have hj := HistoryJointLaw.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 (s.sideAt ref 0) hR _ _ _ d hd hsm
  have := hrun.1
  have hprob : IsProbabilityMeasure d.jointLaw :=
    hj.1 ▸ (Measure.isProbabilityMeasure_map_iff hrun.2.2.2.1.aemeasurable).mpr inferInstance
  have hfst : d.jointLaw.map (fun z => z.1.1) = μ := hμ ▸ hker.2.2.1
  refine ⟨K, hK, fun q hq => hrev q hq, ?_, ?_⟩
  · change IsProbabilityMeasure μ
    rw [← hfst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.fst.aemeasurable).mpr hprob
  · change K ∘ₘ μ = _
    have hchart : ∀ᵐ q ∂μ, q ∈ (chart r.t.τ : Set (Config (s.LevelSite ref 0) s.n)) :=
      hμ ▸ Gap.compactLaw_chart _
    let f : State (s.LevelSite ref 0) Empty s.n × d.Collection → Level s ref 0 :=
      fun z => (d.weights ∅).undo z.1 z.2
    have hf : Measurable f := hnorm.2.2.2.1
    have hmap : K ∘ₘ μ = d.jointLaw.map f := by
      ext B hB
      rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.map_apply hf hB, hJ,
        Measure.bind_apply (hf hB) hL.aemeasurable]
      refine lintegral_congr_ae (hchart.mono fun q hq => ?_)
      have hp : Measurable (fun γ : d.Collection => (spinState q,γ)) :=
        measurable_const.prodMk measurable_id
      have hu : Measurable ((d.weights ∅).undo (spinState q)) := hf.comp measurable_prodMk_left
      change K q B = (((d.weights ∅).law (spinState q)).map (fun γ => (spinState q,γ)))
        (f ⁻¹' B)
      rw [hrev q hq, HistoryWeights.reverse, Measure.map_apply hu hB,
        Measure.map_apply hp (hf hB)]
      rfl
    have hu : Measurable (fun z : State (s.LevelSite ref 0) Empty s.n × d.Collection =>
        Collection.undo z.2 z.1) := by
      have he : (fun z : State (s.LevelSite ref 0) Empty s.n × d.Collection =>
          Collection.undo z.2 z.1) = spinEquiv ∘ f :=
        funext fun z => Prod.ext rfl (Subsingleton.elim _ _)
      rw [he]
      exact spinEquiv.measurable.comp hf
    rw [hmap, show torusLaw s.β (s.sideAt ref 0) (s.sideAt ref 0) s.n =
        d.input.map Prod.fst from hker.1.symm ▸ by rw [hb]]
    exact (Measure.map_map measurable_fst hu).symm.trans
      (congrArg (Measure.map Prod.fst) hj.2.2.1)

/-- The reverse kernel of a change of level, with the law of the coarser level and its image. -/
private theorem step_kernel (hr : r.Valid) (hD : r.ChainInput D) (ref : Bool) (i : Fin s.J) :
    ∃ K : Kernel (Level s ref i.succ) (Level s ref i.castSucc), IsMarkovKernel K ∧
      (letI := (D.steps ref i).order
       ∀ V ∈ (letI := s.levelNeZero hs ref i.succ; chart r.t.τ : Set (Level s ref i.succ)),
         K V = ((s.grid hs ref i).reverseJoint r.φ r.t (D.b i.val) ((D.laws ref).U i.castSucc)
            ((D.laws ref).centres i) ((D.steps ref i).data.weights ∅) V).map
          (fun z => ((D.steps ref i).data.weights ∅).undo z.1 z.2)) ∧
      IsProbabilityMeasure ((D.laws ref).LevelLaw r.t D.b i.succ) ∧
      K ∘ₘ (D.laws ref).LevelLaw r.t D.b i.succ =
        (D.laws ref).LevelLaw r.t D.b i.castSucc := by
  let := (D.steps ref i).order
  let g := s.grid hs ref i
  let d := (D.steps ref i).data
  let U : Config g.X s.n → ℝ := (D.laws ref).U i.castSucc
  let S := (D.laws ref).centres i
  let θ := s.trialRatio D.b i
  let := s.levelNeZero hs ref i.castSucc
  let := s.levelNeZero hs ref i.succ
  obtain ⟨heq, _, hsteps, _⟩ := hD.2.2.2.2.2.2.1 ref
  obtain ⟨hd, hsm, hstep, _, hb, hZ⟩ := hsteps i
  obtain ⟨hg, _, _, _, _, _, _, _, ⟨Sstar, hS⟩, _⟩ := hD.2.2.2.2.2.2.2.2.1 ref i
  have hguard := hD.2.2.2.2.2.2.2.2.2.2.2.1 ref
  have hn := hs.1
  have hθ := heq.1.2.2.2 i.val i.isLt
  have hτ := (hguard i.succ).1.1.2.2.2.2.1
  obtain ⟨K, hK, hrev⟩ := GapChainReverse.exists_step HistoryNormalisation.proof
    HistoryObservationKernel.proof (n := s.n) hn hr.2.2.2.1 hg d hd hsm
    (hguard i.castSucc).1 (hguard i.succ).1 hθ.1 hθ.2 hstep hS.2.1
  have hker := HistoryObservationKernel.proof s.n hn r.φ hr.2.2.2.1 r.t r.Cmove r.Pmove
    r.cDrop r.cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g hg
    (hguard i.castSucc).1 (hguard i.succ).1 d hd hsm U S θ (D.allocation ref i) hθ.1 hθ.2
    hstep (GapChainReverse.centres_smooth hτ hS.2.1)
  let W := g.nextEnergy r.φ r.t d.b (d.b * θ) U S (d.Z ∅)
  have hb' : d.b * θ = D.b (i.val + 1 : ℕ) := by
    have hb0 : D.b i.val ≠ 0 := (heq.1.2.2.1 i.val i.isLt.le).ne'
    dsimp only [θ, Schedule.trialRatio]
    rw [show d.b = D.b i.val from hb]
    field_simp
    push_cast
    rfl
  let Q : Measure (Config g.Y s.n) := (D.laws ref).LevelLaw r.t D.b i.succ
  have hQ : Q = compactLaw r.t (d.b * θ) W := by
    change compactLaw r.t (D.b (i.val + 1 : ℕ))
      (show Config g.Y s.n → ℝ from (D.laws ref).U i.succ) = _
    rw [hb']
    apply Gap.compactLaw_congr
    intro V hV
    have hu : (D.laws ref).U i.succ V =
        g.nextEnergy r.φ r.t (D.b i.val) (D.b (i.val + 1 : ℕ)) U S ((D.laws ref).Zstep i) V := by
      simpa only [Nat.cast_add, Nat.cast_one] using (heq.2.2 i V hV).2
    change (D.laws ref).U i.succ V = _
    rw [hu]
    dsimp only [W]
    rw [hb', ← hZ, hb]
  have hin : d.input.map Prod.fst = (D.laws ref).LevelLaw r.t D.b i.castSucc :=
    hker.1.trans (congrArg (fun b => compactLaw r.t b U) hb)
  let L := g.reverseJoint r.φ r.t d.b U S (d.weights ∅)
  have hnorm := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm ∅ MeasurableSet.empty
  have := hnorm.1
  have hQchart : ∀ᵐ q ∂Q, q ∈ chart r.t.τ := hQ ▸ Gap.compactLaw_chart W
  have hL : AEMeasurable L Q := by
    have hm (A) (hA : MeasurableSet A) :
        Measurable (fun x : (chart r.t.τ : Set (Config g.Y s.n)) => L x A) :=
      hker.2.2.2.2.1 A hA
    have hmeas := Measure.measurable_of_measurable_coe _ hm
    have h' := aemeasurable_restrict_of_measurable_subtype
      (CompactLaws.isOpen_chart r.t.τ).measurableSet (μ := Q) hmeas
    rwa [Measure.restrict_eq_self_of_ae_mem hQchart] at h'
  have hJ : d.jointLaw = Q.bind L := hQ ▸ hker.2.2.2.2.2.2.1
  have hrun := HistoryRunLaw.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm ∅
  have hj := HistoryJointLaw.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm
  have := hrun.1
  have hprob : IsProbabilityMeasure d.jointLaw := by
    rw [← hj.1]
    exact (Measure.isProbabilityMeasure_map_iff hrun.2.2.2.1.aemeasurable).mpr inferInstance
  have hsnd : d.jointLaw.map (fun z => z.1.2) = Q := hQ ▸ hker.2.2.2.2.2.1
  refine ⟨K, hK, fun V hV => ?_, ?_, ?_⟩
  · refine (hrev V hV).trans ?_
    rw [show d.b = D.b i.val from hb]
    rfl
  · change IsProbabilityMeasure Q
    rw [← hsnd]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.snd.aemeasurable).mpr hprob
  · let f : State g.X g.Y s.n × d.Collection → Config g.X s.n :=
      fun z => (d.weights ∅).undo z.1 z.2
    have hf : Measurable f := hnorm.2.2.2.1
    let K' : Kernel (Config g.Y s.n) (Config g.X s.n) := K
    change K' ∘ₘ Q = _
    have hmap : K' ∘ₘ Q = d.jointLaw.map f := by
      ext B hB
      rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.map_apply hf hB, hJ,
        Measure.bind_apply (hf hB) hL]
      refine lintegral_congr_ae (hQchart.mono fun V hV => ?_)
      change K V B = L V (f ⁻¹' B)
      rw [show K V = (L V).map f from hrev V hV]
      exact Measure.map_apply hf hB
    rw [hmap, ← hin, ← hj.2.2.1, Measure.map_map measurable_fst
      (HistorySiteOmission.measurable_collection_undo hd.normalized)]
    rfl

end SigmaModel.CalReferenceSpine

namespace SigmaModel

open Compact Stiff Cal Hist CalReferenceSpine

/-- Reverse kernels of the chain, conditional runs and the joint law of the reference experiment
(P2:L4546–4552, L4654). -/
theorem CalReferenceSpine.proof : CalReferenceSpine.Stmt := by
  intro r hr
  refine ⟨1, le_rfl, ?_⟩
  intro s hs D _ hD ref E₀ hA hback hobs hform
  have hn : 3 ≤ s.n := hs.1
  have (i : Fin (s.J+1)) : Nonempty (Level s ref i) := GapChainReverse.config_nonempty _ hn
  have (i : Fin (s.J+1)) : Nonempty (VArray s ref i) := by
    have : Nonempty (Sph s.n) := by
      have := GapChainReverse.config_nonempty Unit hn
      exact this.map fun q => q ()
    infer_instance
  have : StandardBorelSpace (Vertex s.n) := StandardBorelSpace.prod
  obtain ⟨K₀, hK₀, hrev₀, hprob₀, hinv₀⟩ := initial_kernel hD ref
  choose K hK hrev hprob hinv using step_kernel hr hD ref
  let μ : ∀ i : Fin (s.J+1), Measure (Level s ref i) := fun i =>
    (D.laws ref).LevelLaw r.t D.b i
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := Fin.cases hprob₀ hprob
  have hguard := hD.2.2.2.2.2.2.2.2.2.2.2.1 ref
  have hchart (i : Fin (s.J+1)) :=
    CalReverseMGF.levelSupport_subset_chart (D := D) (t := r.t) (ref := ref) i (hguard i).1
  have hO (i : Fin (s.J+1)) : IsMarkovKernel (E₀.observe i) := hobs i
  have hcore (i : Fin (s.J+1)) : Measurable (fun c : Core s ref => c.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  let jd : Kernel (Core s ref) (Draws s ref) :=
    (E₀.observe (Fin.last s.J)).comap (fun c => c.2 (Fin.last s.J)) (hcore _) ×ₖ
      ResampleCoupled.piKernel (fun i => (E₀.observe i).comap (fun c => c.2 i) (hcore i))
  have hjd : IsMarkovKernel jd := by
    dsimp only [jd]
    infer_instance
  have hsupp : ∀ i : Fin s.J, ∀ V ∈ levelSupport D r.t ref i.succ,
      ∀ᵐ x ∂K i V, x ∈ levelSupport D r.t ref i.castSucc := by
    intro i V hV
    rw [hrev i V (hchart i.succ hV)]
    exact step_support hD ref i V hV
  have hterm : IsMarkovKernel (E₀.appendReverse (Fin.last s.J)) := hback _
  let rev : ReverseKernels s hs ref := ⟨K₀, fun i => K i, E₀.appendReverse (Fin.last s.J)⟩
  refine ⟨runLaw K₀ K μ jd, rev, given K₀ K μ jd, jd, runLaw_prob K₀ K μ jd, hK₀, hterm,
    fun i => hK i, fun i => given_markov K₀ K μ jd i, hjd, ?_, ?_, ?_⟩
  · refine ⟨fun V hV => hrev₀ V (hchart 0 hV), fun i V hV => hrev i V (hchart i.succ hV),
      hform, ?_⟩
    let := s.levelNeZero hs ref (Fin.last s.J)
    let := (D.terminal ref).order
    intro V hV
    have h := hform (Fin.last s.J)
    revert h
    rw [hA.1]
    intro h
    exact h V hV
  · refine ⟨?_, fun i => runLaw_level K₀ K μ jd hinv i, fun i => ?_, fun i V hV => ?_,
      fun V _ => given_zero K₀ K μ jd V, fun i V _ => given_succ K₀ K μ jd i V,
      fun c => ?_, ?_⟩
    · exact (runLaw_base K₀ K μ jd hinv).trans hinv₀
    · have h := runLaw_disintegrates K₀ K μ jd hinv i
      rw [← runLaw_level K₀ K μ jd hinv i] at h
      exact h
    · exact given_mem K₀ K μ jd (S := levelSupport D r.t ref)
        (fun _ => isClosed_closure.measurableSet) hsupp i V hV
    · have h : jd c = (E₀.observe (Fin.last s.J) (c.2 (Fin.last s.J))).prod
          (Measure.pi fun i => E₀.observe i (c.2 i)) := by
        change (((E₀.observe (Fin.last s.J)).comap (fun c : Core s ref => c.2 (Fin.last s.J))
          (hcore _) ×ₖ ResampleCoupled.piKernel
            (fun i => (E₀.observe i).comap (fun c : Core s ref => c.2 i) (hcore i))) c) = _
        rw [Kernel.prod_apply, Kernel.comap_apply, ResampleCoupled.piKernel_apply]
        rfl
      exact h
    · change runLaw K₀ K μ jd = ((runLaw K₀ K μ jd).map Prod.fst) ⊗ₘ jd
      rw [show (runLaw K₀ K μ jd).map Prod.fst =
        chain K₀ K (Fin.last s.J) ∘ₘ μ (Fin.last s.J) from Measure.fst_compProd _ _]
      rfl
  · intro i
    rw [show (runLaw K₀ K μ jd).map (Run.v i) = μ i from runLaw_level K₀ K μ jd hinv i]
    let := s.levelNeZero hs ref i
    exact compactLaw_closure_compl r.t (D.b i.val) ((D.laws ref).U i)

end SigmaModel
