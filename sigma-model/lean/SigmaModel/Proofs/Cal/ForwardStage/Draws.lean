module

public import SigmaModel.Proofs.Cal.ForwardStage.Local
public import SigmaModel.Proofs.Cal.ForwardStage.HistoryJoint
public import SigmaModel.Proofs.Cal.ForwardStage.Noise
public import SigmaModel.Proofs.Cal.ForwardStage.Terminal

/-!
# The input and readout of the three forward stages, P2:L4633–4646
An initial stage adds no observations, a grid change samples independent block noises,
and a terminal stage reads the vertices through their product posterior.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist

namespace SigmaModel.CalForwardStage

private theorem drop_seed {A U B : Type*} [MeasurableSpace A] [MeasurableSpace U]
    [MeasurableSpace B] (μ : Measure A) (ν : Measure U) [IsProbabilityMeasure ν]
    (f : A → B) (hf : Measurable f) :
    (μ.prod ν).map (fun z => f z.1) = μ.map f := by
  have hm : ((μ.prod ν).map Prod.fst).map f = (μ.prod ν).map (fun z => f z.1) :=
    Measure.map_map hf measurable_fst
  rw [← hm, Measure.map_fst_prod, measure_univ, one_smul]

private theorem spin_input {R n : ℕ} [NeZero R] {J : Type} [Fintype J] [LinearOrder J]
    (d : StepData (Site R R) Empty (Site R R) J n) (μ : Measure (Config (Site R R) n))
    (h : d.input.map Prod.fst = μ) :
    (μ.prod (siteUniformLaw R)).map (fun z => spinState z.1) = d.input := by
  have hf : Measurable (spinState (R := R) (n := n)) :=
    measurable_id.prodMk measurable_const
  rw [drop_seed _ _ _ hf, ← h, Measure.map_map hf measurable_fst]
  have he : spinState ∘ Prod.fst = (id : State (Site R R) Empty n → _) := by
    funext z
    exact Prod.ext rfl (funext fun x => x.elim)
  rw [he, Measure.map_id]

private theorem spin_input_local {R n : ℕ} [NeZero R] {J : Type}
    (d : StepData (Site R R) Empty (Site R R) J n) (A : Finset (Site R R))
    {q q' : Config (Site R R) n} (h : ∀ x, d.block x ∈ A → q x = q' x) :
    d.Agree A (spinState q) (spinState q') := by
  intro x hx
  cases x with
  | inl x => exact h x hx
  | inr y => exact y.elim

private theorem read_spins {X Y J O : Type} [Fintype X] [Fintype Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (d : StepData X Y (Site R R) J n) {v : State X Y n → Config O n}
    (hv : Measurable v)
    (hu : Measurable (fun z : State X Y n × d.Collection => (d.weights ∅).undo z.1 z.2))
    (μ : Measure (Config X n × Config O n))
    (h : d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, v z.1)) = μ) :
    ((d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z.1))).prod (siteUniformLaw R)).map
      (fun z => (z.1.1, v z.1.2)) = μ := by
  have hf : Measurable (fun z : Config X n × State X Y n => (z.1,v z.2)) :=
    measurable_fst.prodMk (hv.comp measurable_snd)
  rw [drop_seed _ _ _ hf, Measure.map_map hf (hu.prodMk measurable_fst)]
  exact h

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
  {E : Reference D ref} {r : Rules}

theorem initial_stageDraw (hE : E.Valid r) :
    letI := s.levelNeZero hs ref 0
    letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    letI := (D.initial ref).order
    let d := (D.initial ref).data
    Nonempty (StageDraw d (fun x => {x}) (E.P.map (fun z => (z.q,z.v 0)))) := by
  let := s.levelNeZero hs ref 0
  let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
  let := (D.initial ref).order
  let d := (D.initial ref).data
  let μ := E.P.map (fun z => (z.q,z.v 0))
  obtain ⟨hh, hm, hstep, _, _⟩ := (hE.1.2.2.2.2.2.2.1 ref).2.1
  have hR := hs.2.2.2.2.2.2.2.2.1 ref 0 (Nat.zero_le _)
  have hnorm := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hh.positive.1 hh.positive.2.2.1 hh.positive.2.2.2 _ hR _ _ _ d hh hm ∅ MeasurableSet.empty
  have hpair := initial_history_pair hE
  have hμ : μ.map Prod.fst = E.P.map Run.q :=
    Measure.map_map measurable_fst (measurable_q.prodMk (measurable_v 0))
  refine ⟨⟨fun z => spinState z.1, fun z => z.1.1, ?_, measurable_fst.fst, fun _ => rfl,
    spin_input d _ (hpair.2.trans hμ.symm), fun A _ _ h _ => spin_input_local d A h, ?_, ?_⟩⟩
  · exact measurable_fst.prodMk measurable_const
  · intro x z z' ha _
    apply ha (Sum.inl x)
    change (D.initial ref).data.block x ∈ ({x} : Finset _)
    rw [hstep.1]
    exact Finset.mem_singleton_self x
  · exact read_spins d measurable_fst hnorm.2.2.2.1 μ hpair.1

theorem observation_stageDraw (hr : r.Valid) (hE : E.Valid r) (i : Fin s.J) :
    letI := (D.steps ref i).order
    let d := (D.steps ref i).data
    Nonempty (StageDraw d (fun x => {x}) (E.P.map (fun z => (z.v i.castSucc,z.v i.succ)))) := by
  let := (D.steps ref i).order
  let g := s.grid hs ref i
  let d := (D.steps ref i).data
  let μ : Measure (Config g.X s.n × Config g.Y s.n) :=
    E.P.map (fun z => (z.v i.castSucc,z.v i.succ))
  let := s.levelNeZero hs ref i.castSucc
  let U := (D.laws ref).U i.castSucc
  have hCI := hE.1
  obtain ⟨_, _, hstepI, _⟩ := hCI.2.2.2.2.2.2.1 ref
  obtain ⟨hh, hm, hstep, _, hb, _⟩ := hstepI i
  have hguards := hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref
  have hf := hs.2.2.2.2.2.2.2.2.1 ref i.val i.isLt.le
  have hg := hs.2.2.2.2.2.2.2.2.1 ref i.succ.val (by omega)
  have hnorm := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hh.positive.1 hh.positive.2.2.1 hh.positive.2.2.2 g.coarse hg _ _ _ d hh hm
    ∅ MeasurableSet.empty
  obtain ⟨F,hF,hfst,hmap,hlocal⟩ := observation_draw d hh hs.1 hf r.φ r.t
    (hguards i.castSucc).1 U hstep
  have hμ : μ.map Prod.fst = compactLaw r.t d.b U := by
    have h₁ : μ.map Prod.fst = E.P.map (Run.v i.castSucc) :=
      Measure.map_map measurable_fst ((measurable_v i.castSucc).prodMk (measurable_v i.succ))
    have h₂ : E.P.map (Run.v i.castSucc) = compactLaw r.t (D.b i.val) U :=
      hE.2.2.2.2.2.1.2.1 i.castSucc
    exact h₁.trans (h₂.trans (congrArg (fun b => compactLaw r.t b U) hb.symm))
  refine ⟨⟨F, fun z => z.1.2, hF, measurable_fst.snd, hfst, ?_, ?_, ?_, ?_⟩⟩
  · change ((μ.map Prod.fst).prod _).map F = d.input
    rw [hμ]
    exact hmap
  · intro A z z' h hu
    apply hlocal A z z' _ hu
    simpa only [hstep.1] using h
  · intro x z z' ha _
    exact ha (Sum.inr x) (by simp [StepData.blockOf, Sum.elim_inr, hstep.2.1])
  · exact read_spins d measurable_snd hnorm.2.2.2.1 μ (observation_history_pair hr hE i).1

theorem terminal_stageDraw (sampling : CalSamplingLaw.Stmt) (hr : r.Valid) (hE : E.Valid r)
    [NeZero (s.sideAt ref (Fin.last s.J) / s.mesh)] :
    let i := Fin.last s.J
    letI := s.levelNeZero hs ref i
    letI := (D.terminal ref).order
    let d := (D.terminal ref).data
    Nonempty (StageDraw d (incident (R := s.sideAt ref i) (K := s.mesh))
      (E.P.map (fun z => (z.v i,z.ω)))) := by
  let i := Fin.last s.J
  let := s.levelNeZero hs ref i
  let := (D.terminal ref).order
  let d := (D.terminal ref).data
  let μ := E.P.map (fun z => (z.v i,z.ω))
  obtain ⟨F,hF,hlocal,hmap⟩ := terminal_draw sampling hr hE
  obtain ⟨hh, hm, hstep, _, _⟩ := (hE.1.2.2.2.2.2.2.1 ref).2.2.2
  have hR := hs.2.2.2.2.2.2.2.2.1 ref i.val (by omega)
  have hnorm := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hh.positive.1 hh.positive.2.2.1 hh.positive.2.2.2 _ hR _ _ _ d hh hm ∅ MeasurableSet.empty
  have hrun := HistoryRunLaw.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hh.positive.1 hh.positive.2.2.1 hh.positive.2.2.2 _ hR _ _ _ d hh hm ∅
  have hjoint := (HistoryJointLaw.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hh.positive.1 hh.positive.2.2.1 hh.positive.2.2.2 _ hR _ _ _ d hh hm).1
  have := hrun.1
  have : IsProbabilityMeasure d.jointLaw := hjoint ▸
    (Measure.isProbabilityMeasure_map_iff hrun.2.2.2.1.aemeasurable).2 inferInstance
  have hμ : μ.map Prod.fst = E.P.map (Run.v i) :=
    Measure.map_map measurable_fst ((measurable_v i).prodMk measurable_ω)
  refine ⟨⟨fun z => spinState z.1, fun z => F (z.1.1,z.2), measurable_fst.prodMk measurable_const,
    hF.comp (measurable_fst.fst.prodMk measurable_snd), fun _ => rfl,
    spin_input d _ ((terminal_input hE).trans hμ.symm),
    fun A _ _ h _ => spin_input_local d A h, ?_, ?_⟩⟩
  · intro y z z' h hu
    exact hlocal y z.1.1 z'.1.1 z.2 z'.2
      (fun x hx => h (Sum.inl x) (by simpa [StepData.blockOf, hstep.1] using hx)) hu
  · let a : State (s.LevelSite ref i) Empty s.n × d.Collection →
        Config (s.LevelSite ref i) s.n × State (s.LevelSite ref i) Empty s.n :=
      fun z => ((d.weights ∅).undo z.1 z.2,z.1)
    let b : Config (s.LevelSite ref i) s.n × State (s.LevelSite ref i) Empty s.n →
        Config (s.LevelSite ref i) s.n × Config (s.LevelSite ref i) s.n :=
      fun z => (z.1,z.2.1)
    have ha : Measurable a := hnorm.2.2.2.1.prodMk measurable_fst
    have hb : Measurable b := measurable_fst.prodMk measurable_snd.fst
    have : IsProbabilityMeasure (d.jointLaw.map a) :=
      (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
    let U := siteUniformLaw (s.sideAt ref i)
    let f : (Level s ref i × Level s ref i) × SiteUniforms (s.sideAt ref i) → _ :=
      fun z => (z.1.1, F (z.1.2,z.2))
    have hf : Measurable f :=
      measurable_fst.fst.prodMk (hF.comp (measurable_fst.snd.prodMk measurable_snd))
    let g := Prod.map b (id : SiteUniforms (s.sideAt ref i) → _)
    have hg : Measurable g := (hb.comp measurable_fst).prodMk measurable_snd
    have hmap' : ((d.jointLaw.map a).prod U).map g =
        (((d.jointLaw.map a).map b).prod U) := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map (d.jointLaw.map a) U hb
          (measurable_id : Measurable (id : SiteUniforms (s.sideAt ref i) → _))).symm
    change ((d.jointLaw.map a).prod U).map (f ∘ g) = μ
    rw [← Measure.map_map hf hg, hmap', Measure.map_map hb ha]
    exact hmap

end SigmaModel.CalForwardStage

