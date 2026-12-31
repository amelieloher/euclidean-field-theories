module

public import SigmaModel.Statements.Tilt.Recorded
import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
import SigmaModel.Proofs.Tilt.Recorded.Step
import SigmaModel.Proofs.Tilt.Recorded.Laws
import SigmaModel.Proofs.Tilt.Recorded.Prefix

/-!
# `TiltRecordedReference` (P2:L5534–5538, L5554–5563)

The recorded reference run is the backward chain of `Chain.lean`: the top spin field has its
reference law, the record of step `i` is drawn from the reverse joint law at the coarse field, and
the fine field is the one the record was drawn from. The microscopic spins and the vertices are
then drawn by the kernels of the reference experiment. The spins have the law of the reference
experiment (`Prefix.lean`), and a record is a forward draw given everything finer
(`Laws.lean`). No disintegration over the space of records is used.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open SigmaModel.Cal
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

private theorem map_comap_compProd {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ρ : Measure A) [SFinite ρ] {c : A → B} (hc : Measurable c)
    (κ : Kernel B C) [IsSFiniteKernel κ] :
    (ρ ⊗ₘ κ.comap c hc).map (fun p => (c p.1, p.2)) = ρ.map c ⊗ₘ κ := by
  have hm : Measurable fun p : A × C => (c p.1, p.2) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun p : A × C => f (c p.1, p.2) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hfm, Measure.lintegral_compProd hf,
    lintegral_map hf.lintegral_kernel_prod_right' hc]
  rfl

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}

/-- A state of the recorded chain: the records of all steps and all spin fields. -/
private abbrev RecState (D : Chain s hs) := ChainState (Level s true) (Record D)

/-- The core of the recorded chain: the microscopic spins and all spin fields. -/
private def coreOf (p : RecState D × Level s true 0) : Core s true := (p.2, p.1.2)

/-- The part of a state which is coarser than the step `i`. -/
private def coarseOf (i : Fin s.J) (ω : RecState D) : Coarser D i :=
  (fun k => ω.2 k.val, fun k => ω.1 k.val)

/-- The part of a state which is finer than the step `i`. -/
private def finerOf (i : Fin s.J) (p : RecState D × Level s true 0) : Finer D i :=
  ((p.2, fun k => p.1.2 k.val), fun k => p.1.1 k.val)

private theorem measurable_coreOf : Measurable (coreOf (D := D)) :=
  measurable_snd.prodMk measurable_fst.snd

private theorem measurable_record (i : Fin s.J) : Measurable fun ω : RecState D => ω.1 i :=
  (measurable_pi_apply i).comp measurable_fst

private theorem measurable_level (k : Fin (s.J+1)) : Measurable fun ω : RecState D => ω.2 k :=
  (measurable_pi_apply k).comp measurable_snd

private theorem measurable_coarseOf (i : Fin s.J) : Measurable (coarseOf (D := D) i) :=
  (Measurable.of_eval fun k => measurable_level k.val).prodMk
    (Measurable.of_eval fun k => measurable_record k.val)

private theorem measurable_finerOf (i : Fin s.J) : Measurable (finerOf (D := D) i) :=
  (measurable_snd.prodMk (Measurable.of_eval fun k =>
    (measurable_level k.val).comp measurable_fst)).prodMk
    (Measurable.of_eval fun k => (measurable_record k.val).comp measurable_fst)

private theorem measurable_coarseInput (i : Fin s.J) : Measurable (coarseInput D i) :=
  (measurable_pi_apply (⟨i.succ, le_rfl⟩ : {k : Fin (s.J+1) // i.succ ≤ k})).comp measurable_fst

private theorem measurable_fineInput (i : Fin s.J) : Measurable (fineInput D i) :=
  (measurable_pi_apply (⟨i.castSucc, le_rfl⟩ : {k : Fin (s.J+1) // k ≤ i.castSucc})).comp
    measurable_fst.snd

/-- The spins of the recorded chain have the law of the reference experiment. -/
private theorem core_law [∀ i : Fin s.J, Nonempty (Record D i)]
    [∀ k : Fin (s.J+1), Nonempty (Level s true k)] (hE : E.Valid r)
    {K : ∀ i : Fin s.J, Kernel (Level s true i.succ) (Record D i)} [∀ i, IsMarkovKernel (K i)]
    (hu : ∀ i, Measurable (recordUndo D i))
    (hstep : ∀ i : Fin s.J, ∀ V : Level s true i.succ, V ∈ levelSupport D r.t true i.succ →
      E.reverse.steps i V = (K i V).map (recordUndo D i))
    (hmarg : ∀ i : Fin s.J,
      E.reverse.steps i ∘ₘ E.P.map (Run.v i.succ) = E.P.map (Run.v i.castSucc))
    (μ : (k : Fin (s.J+1)) → Measure (Level s true k)) (hμdef : ∀ k, μ k = E.P.map (Run.v k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (init : Kernel (Level s true 0) (Level s true 0)) [IsMarkovKernel init]
    (hinit : init = E.reverse.initial) (h0 : Measurable fun ω : RecState D => ω.2 0) :
    (chainLaw K (recordUndo D) μ ⊗ₘ init.comap (fun ω : RecState D => ω.2 0) h0).map coreOf =
      E.P.map Prod.fst := by
  have he := hE
  obtain ⟨_, _, _, hM, _, hlaw, _, _, _, _⟩ := he
  obtain ⟨_, _, hdis, _, _, _, _, _⟩ := hlaw
  have : IsProbabilityMeasure E.P := hM.1
  have hmo := measurable_prefixOf (s := s) (Z := Record D) (Fin.last s.J)
  have hm := measurable_prefix (s := s) (Fin.last s.J)
  have hpre : (chainLaw K (recordUndo D) μ ⊗ₘ
        init.comap (fun ω : RecState D => ω.2 0) h0).map (prefixOf (Fin.last s.J)) =
      E.P.map (Run.prefix (Fin.last s.J)) := by
    have hlast := prefix_law (K := K) (u := recordUndo D) hE hu hstep hmarg (Fin.last s.J)
    rw [← hμdef, ← hinit] at hlast
    have : IsMarkovKernel (E.givenV (Fin.last s.J)) := hM.2.2.2.2.2.2.1 _
    have hE' : E.P = E.givenV (Fin.last s.J) ∘ₘ μ (Fin.last s.J) := by
      have h := congrArg (Measure.map Prod.snd) (hdis (Fin.last s.J))
      have hpm : Measurable fun z : Run s true => (z.v (Fin.last s.J), z) :=
        (CalForwardStage.measurable_v _).prodMk measurable_id
      rw [Measure.map_map measurable_snd hpm, ← hμdef] at h
      exact (Measure.map_id.symm.trans h).trans (Measure.snd_compProd _ _)
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgo : Measurable fun p => g (prefixOf (s := s) (Z := Record D) (Fin.last s.J) p) :=
      hg.comp hmo
    have hgr : Measurable fun z : Run s true => g (Run.prefix (Fin.last s.J) z) := hg.comp hm
    have href : ∫⁻ z, g (Run.prefix (Fin.last s.J) z) ∂E.P =
        ∫⁻ v, ∫⁻ z, g (Run.prefix (Fin.last s.J) z) ∂E.givenV (Fin.last s.J) v
          ∂μ (Fin.last s.J) :=
      (congrArg (fun ν => ∫⁻ z, g (Run.prefix (Fin.last s.J) z) ∂ν) hE').trans
        (Measure.lintegral_bind (Kernel.aemeasurable _) hgr.aemeasurable)
    rw [lintegral_map hg hmo, lintegral_map hg hm,
      lintegral_chain (K := K) hu μ init h0 hgo, href]
    refine lintegral_congr_ae (hlast.mono fun v hv => ?_)
    have h := congrArg (fun ν => ∫⁻ p, g p ∂ν) hv
    exact (lintegral_map hg hmo).symm.trans (h.trans (lintegral_map hg hm))
  let e : Prefix s true (Fin.last s.J) → Core s true :=
    fun p => (p.1, fun k => p.2 ⟨k, Fin.le_last k⟩)
  have hem : Measurable e := measurable_fst.prodMk (Measurable.of_eval fun k =>
    (measurable_pi_apply (⟨k, Fin.le_last k⟩ : {j // j ≤ Fin.last s.J})).comp measurable_snd)
  have h := congrArg (Measure.map e) hpre
  rw [Measure.map_map hem hmo, Measure.map_map hem hm] at h
  exact h

private theorem main [∀ i : Fin s.J, Nonempty (Record D i)]
    [∀ k : Fin (s.J+1), Nonempty (Level s true k)] (hr : r.Valid) (hE : E.Valid r) :
    ∃ P : Measure (RecordedRun D), IsRecorded r E P := by
  have : ∀ k : Fin (s.J+1), MeasurableSingletonClass (Level s true k) := fun k => by
    have := s.levelNeZero hs true k
    infer_instance
  choose K hKm hK hfib hKμ using fun i => exists_reverse hr hE i
  choose Q hQm hQ hQμ using fun i => exists_forward hr hE i
  have he := hE
  obtain ⟨_, _, _, hM, hrev, hlaw, _, _, _, _⟩ := he
  have : IsProbabilityMeasure E.P := hM.1
  have : IsMarkovKernel E.jointDraws := hM.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, hdraw⟩ := hlaw
  have hu : ∀ i, Measurable (recordUndo D i) := measurable_recordUndo hE
  obtain ⟨μ, hμdef⟩ : ∃ μ : (k : Fin (s.J+1)) → Measure (Level s true k),
      ∀ k, μ k = E.P.map (Run.v k) := ⟨_, fun _ => rfl⟩
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k => by
    rw [hμdef]
    exact (Measure.isProbabilityMeasure_map_iff
      (CalForwardStage.measurable_v k).aemeasurable).2 inferInstance
  obtain ⟨init, hinit⟩ : ∃ init : Kernel (Level s true 0) (Level s true 0),
      init = E.reverse.initial := ⟨_, rfl⟩
  have : IsMarkovKernel init := by
    rw [hinit]
    exact hM.2.1
  -- the two disintegrations of the joint law of a step
  have hundo : ∀ i : Fin s.J, (K i ∘ₘ μ i.succ).map (fun z => (recordUndo D i z, z)) =
      μ i.castSucc ⊗ₘ Q i := fun i => by
    rw [hμdef, hμdef, show K i ∘ₘ E.P.map (Run.v i.succ) = _ from hKμ i]
    exact hQμ i
  have hμ : ∀ i : Fin s.J, (K i ∘ₘ μ i.succ).map (recordUndo D i) = μ i.castSucc := fun i => by
    have h := congrArg (Measure.map Prod.fst) (hundo i)
    have hpm : Measurable fun z => (recordUndo D i z, z) := (hu i).prodMk measurable_id
    rw [Measure.map_map measurable_fst hpm] at h
    have := hQm i
    exact h.trans (Measure.fst_compProd _ _)
  have hstep : ∀ i : Fin s.J, ∀ V : Level s true i.succ, V ∈ levelSupport D r.t true i.succ →
      E.reverse.steps i V = (K i V).map (recordUndo D i) := fun i V hV => by
    refine (hrev.2.1 i V hV).trans ?_
    rw [hK i V hV]
    rfl
  have hsupp : ∀ i : Fin s.J, ∀ᵐ V ∂μ i.succ, V ∈ levelSupport D r.t true i.succ := fun i => by
    rw [hμdef]
    exact CalForwardStage.ae_levelSupport hE i.succ
  have hmarg : ∀ i : Fin s.J,
      E.reverse.steps i ∘ₘ E.P.map (Run.v i.succ) = E.P.map (Run.v i.castSucc) := fun i => by
    rw [← hμdef, ← hμdef]
    have hae : ∀ᵐ V ∂μ i.succ, E.reverse.steps i V = (K i).map (recordUndo D i) V :=
      (hsupp i).mono fun V hV => (hstep i V hV).trans (Kernel.map_apply _ (hu i) _).symm
    refine (Measure.bind_congr_right hae).trans ?_
    exact (Measure.map_comp _ _ (hu i)).symm.trans (hμ i)
  -- the recorded chain
  have h0 : Measurable fun ω : RecState D => ω.2 0 := measurable_level 0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Measure (RecState D), Λ = chainLaw K (recordUndo D) μ := ⟨_, rfl⟩
  have : IsProbabilityMeasure Λ := by
    rw [hΛ]
    exact isProbability_chainLaw hu μ
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ Λ₁ : Measure (RecState D × Level s true 0),
      Λ₁ = Λ ⊗ₘ init.comap (fun ω : RecState D => ω.2 0) h0 := ⟨_, rfl⟩
  have : IsProbabilityMeasure Λ₁ := by
    rw [hΛ₁]
    infer_instance
  -- s-finiteness is given directly: the search over the concrete state types is very slow
  have : SigmaFinite Λ := IsFiniteMeasure.toSigmaFinite Λ
  have : SigmaFinite Λ₁ := IsFiniteMeasure.toSigmaFinite Λ₁
  have : SFinite Λ := instSFiniteOfSigmaFinite
  have : SFinite Λ₁ := instSFiniteOfSigmaFinite
  have hcore : Measurable (coreOf (D := D)) := measurable_coreOf
  let asm : (RecState D × Level s true 0) × Draws s true → RecordedRun D :=
    fun p => ((coreOf p.1, p.2), p.1.1.1)
  have hasm : Measurable asm :=
    ((hcore.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst.fst.fst
  let back : RecordedRun D → RecState D × Level s true 0 :=
    fun z => ((z.2, z.1.1.2), z.1.1.1)
  have hback : Measurable back :=
    (measurable_snd.prodMk measurable_fst.fst.snd).prodMk measurable_fst.fst.fst
  obtain ⟨P, hP⟩ : ∃ P : Measure (RecordedRun D),
      P = (Λ₁ ⊗ₘ E.jointDraws.comap coreOf hcore).map asm := ⟨_, rfl⟩
  have hPprob : IsProbabilityMeasure P := by
    rw [hP]
    exact (Measure.isProbabilityMeasure_map_iff hasm.aemeasurable).2 inferInstance
  have hPback : P.map back = Λ₁ := by
    rw [hP, Measure.map_map hback hasm]
    exact Measure.fst_compProd _ _
  have hPmap : ∀ {β : Type} [MeasurableSpace β] (f : RecState D × Level s true 0 → β),
      Measurable f → P.map (fun z => f (back z)) = Λ₁.map f := fun f hf => by
    rw [← hPback, Measure.map_map hf hback]
    rfl
  have hΛfst : Λ₁.map Prod.fst = Λ := by
    rw [hΛ₁]
    exact Measure.fst_compProd _ _
  have hΛcore : Λ₁.map coreOf = E.P.map Prod.fst := by
    rw [hΛ₁, hΛ]
    exact core_law hE hu hstep hmarg μ hμdef init hinit h0
  have hPfst : P.map Prod.fst = E.P := by
    have h1 : P.map Prod.fst = (Λ₁ ⊗ₘ E.jointDraws.comap coreOf hcore).map
        (fun p => (coreOf p.1, p.2)) := by
      rw [hP, Measure.map_map measurable_fst hasm]
      rfl
    rw [h1, map_comap_compProd, hΛcore, ← hdraw]
  refine ⟨P, hPprob, hPfst, fun i => ?_⟩
  intro g
  let := (D.steps true i).order
  intro d
  have := hKm i
  have := hQm i
  -- the record lies above its two spin fields
  have hgood : ∀ᵐ ω ∂Λ, (ω.1 i).1.2 = ω.2 i.succ ∧ recordUndo D i (ω.1 i) = ω.2 i.castSucc := by
    let G : Set (Level s true i.succ × Record D i × Level s true i.castSucc) :=
      {t | t.2.1.1.2 = t.1 ∧ recordUndo D i t.2.1 = t.2.2}
    have hG : MeasurableSet G := by
      have h1 : Measurable fun t : Level s true i.succ × Record D i × Level s true i.castSucc =>
          (show Level s true i.succ from t.2.1.1.2) := measurable_snd.fst.fst.snd
      exact (measurableSet_eq_fun h1 measurable_fst).inter
        (measurableSet_eq_fun ((hu i).comp measurable_snd.fst) measurable_snd.snd)
    have h := ae_record (K := K) (u := recordUndo D) hu μ hμ i
      (T := levelSupport D r.t true i.succ) (hsupp i) (G := G) hG
      (fun V hV => (hfib i V hV).mono fun z hz => ⟨hz, rfl⟩)
    rw [← hΛ] at h
    exact h
  -- given everything coarser
  have hrevP : P.map (fun z => (coarserRead D i z, z.2 i)) =
      (P.map (coarserRead D i)) ⊗ₘ (K i).comap (coarseInput D i) (measurable_coarseInput i) := by
    have hcm := measurable_coarseOf (D := D) i
    have hpm : Measurable fun ω : RecState D => (coarseOf i ω, ω.1 i) :=
      hcm.prodMk (measurable_record i)
    have h1 : P.map (fun z => (coarserRead D i z, z.2 i)) =
        Λ.map (fun ω => (coarseOf i ω, ω.1 i)) := by
      refine (hPmap (fun p => (coarseOf i p.1, p.1.1 i)) (hpm.comp measurable_fst)).trans ?_
      rw [← hΛfst, Measure.map_map hpm measurable_fst]
      rfl
    have h2 : P.map (coarserRead D i) = Λ.map (coarseOf i) := by
      refine (hPmap (fun p => coarseOf i p.1) (hcm.comp measurable_fst)).trans ?_
      rw [← hΛfst, Measure.map_map hcm measurable_fst]
      rfl
    rw [h1, h2, hΛ]
    exact coarse_record (K := K) (u := recordUndo D) hu μ hμ i (coarseOf i) rfl
      (coarseInput D i) (measurable_coarseInput i) (fun ω => rfl)
  -- given everything finer
  have hfwdP : P.map (fun z => (finerRead D i z, z.2 i)) =
      (P.map (finerRead D i)) ⊗ₘ (Q i).comap (fineInput D i) (measurable_fineInput i) := by
    have hFm := measurable_finerOf (D := D) i
    have h1 : P.map (fun z => (finerRead D i z, z.2 i)) =
        Λ₁.map (fun p => (finerOf i p, p.1.1 i)) :=
      hPmap (fun p => (finerOf i p, p.1.1 i))
        (hFm.prodMk ((measurable_record i).comp measurable_fst))
    have h2 : P.map (finerRead D i) = Λ₁.map (finerOf i) := hPmap (finerOf i) hFm
    rw [h1, h2, hΛ₁, hΛ]
    exact finer_record (K := K) (u := recordUndo D) hu μ hμ init h0 i (Q i) (hundo i)
      (finerOf i) rfl (fineInput D i) (measurable_fineInput i) (fun x y => rfl)
  refine ⟨K i, hKm i, hK i, ?_, ⟨measurable_coarseInput i, hrevP⟩, Q i, hQm i, hQ i,
    measurable_fineInput i, hfwdP⟩
  refine ae_of_ae_map (p := fun p => (p.1.1 i).1.2 = p.1.2 i.succ ∧
    recordUndo D i (p.1.1 i) = p.1.2 i.castSucc) hback.aemeasurable ?_
  rw [hPback]
  refine ae_of_ae_map (p := fun ω : RecState D => (ω.1 i).1.2 = ω.2 i.succ ∧
    recordUndo D i (ω.1 i) = ω.2 i.castSucc) measurable_fst.aemeasurable ?_
  rw [hΛfst]
  exact hgood

end SigmaModel.TiltRecordedReference

namespace SigmaModel

/-- The reference experiment of `Cal` extends by the histories of its steps: the record of a step
has the reverse joint law given everything coarser and the law of the forward draw given everything
finer (P2:L5534–5538, L5554–5563). -/
theorem TiltRecordedReference.proof : TiltRecordedReference.Stmt := by
  intro r hr s hs D E hE
  have : ∀ i : Fin s.J, Nonempty (Record D i) := TiltRecordedReference.nonempty_record D
  have : ∀ k : Fin (s.J+1), Nonempty (Level s true k) := fun k => by
    have := TiltRecordedReference.nonempty_sph (n := s.n) hs.1
    exact ⟨fun _ => Classical.arbitrary _⟩
  exact TiltRecordedReference.main hr hE

end SigmaModel
