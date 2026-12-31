module

public import SigmaModel.Statements.Tilt.PathTerm
public import SigmaModel.Proofs.Tilt.MarginChain.Forward

/-!
# Laws along a coupled descent, for `TiltMarginChain` (P2:L5615–5621, L5726–5730)
The fields of both runs keep laws which are absolutely continuous with respect to the law of the
reference at their level. A bound of the draw of each step, given the inputs in the support,
then multiplies along the descent.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltMarginChain

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Cal.Reference D true}
  {r : Cal.Rules}

/-- The tilted and re-drawn run is absolutely continuous with respect to the reference. -/
theorem uk_ac (hE : E.Valid r) (k lo : Fin (s.J+1)) (T : Measure (Cal.Run s true))
    (hT : T ≪ E.P) : (E.Uk k T).map (Cal.Run.v lo) ≪ E.P.map (Cal.Run.v lo) := by
  have hM := hE.2.2.2.1
  have : IsProbabilityMeasure E.P := hM.1
  have hdis : ∀ i : Fin (s.J+1), E.givenV i ∘ₘ E.P.map (Cal.Run.v i) = E.P := by
    intro i
    have : IsMarkovKernel (E.givenV i) := hM.2.2.2.2.2.2.1 i
    have h := congrArg (Measure.map Prod.snd) (hE.2.2.2.2.2.1.2.2.1 i)
    have hself : Measurable fun z : Cal.Run s true => (Cal.Run.v i z, z) :=
      (CalForwardStage.measurable_v i).prodMk measurable_id
    rw [Measure.map_map measurable_snd hself] at h
    change E.P.map id = _ at h
    rw [Measure.map_id] at h
    exact (h.trans (Measure.snd_compProd _ _)).symm
  have h0 : E.T0 T ≪ E.P :=
    ((hT.map (CalForwardStage.measurable_v (Fin.last s.J))).comp_right
      (E.givenV (Fin.last s.J))).trans (hdis (Fin.last s.J)).le.absolutelyContinuous
  have hU : E.Uk k T ≪ E.P :=
    ((h0.map (CalForwardStage.measurable_v k)).comp_right (E.givenV k)).trans
      (hdis k).le.absolutelyContinuous
  exact hU.map (CalForwardStage.measurable_v lo)

theorem measurable_field (k : Fin (s.J+1)) : Measurable fun ω : DescentSample D => ω.1 k :=
  (measurable_pi_apply (X := FieldPair s) k).comp measurable_fst

theorem measurable_draw (l : Fin s.J) : Measurable fun ω : DescentSample D => ω.2 l :=
  (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd

theorem measurable_descentPast (l : Fin s.J) : Measurable (descentPast D l) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} =>
      measurable_field (D := D) k.val
  · exact Measurable.of_eval fun m : {m : Fin s.J // m < l} => measurable_draw (D := D) m.val

variable {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
  {lo hi : Fin (s.J+1)} {π : Measure (FieldPair s lo)} {Q : Measure (DescentSample D)}

/-- If a draw has, given the past, the law of a kernel at the past, then an integral of the
past and the draw is the iterated integral. -/
theorem lintegral_past_draw {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (Q : Measure Ω) [IsProbabilityMeasure Q] (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) (K : Kernel α β) [IsMarkovKernel K]
    (h : Q.map (fun ω => (X ω, Y ω)) = Q.map X ⊗ₘ K) (f : α → β → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (X ω) (Y ω) ∂Q = ∫⁻ ω, ∫⁻ z, f (X ω) z ∂K (X ω) ∂Q := by
  have : IsProbabilityMeasure (Q.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hpair : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have h1 : ∫⁻ ω, f (X ω) (Y ω) ∂Q = ∫⁻ q, Function.uncurry f q ∂(Q.map X ⊗ₘ K) := by
    rw [← h, lintegral_map hf hpair]
    rfl
  rw [h1, Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := K)) hX]
  rfl

/-- The draw of a step is made from its kernel at the inputs of the step. -/
theorem lintegral_step (hQ : IsDescent D lo hi κ π Q) (l : Fin s.J) [IsMarkovKernel (κ l)]
    (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi) (f : DescentPast D l → StepDraw D l → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (descentPast D l ω) (ω.2 l) ∂Q =
      ∫⁻ ω, ∫⁻ z, f (descentPast D l ω) z ∂κ l (ω.1 l.castSucc) ∂Q := by
  have : IsProbabilityMeasure Q := hQ.1
  exact lintegral_past_draw Q (descentPast D l) (fun ω => ω.2 l)
    (measurable_descentPast (D := D) l) (measurable_draw l)
    ((κ l).comap (pastInput D l) (measurable_pastInput D l)) (hQ.2.2 l hl hh).1 f hf

theorem measurable_stepOutput (hE : E.Valid r) (l : Fin s.J) :
    Measurable fun q : StepInput s hs l × StepDraw D l => stepOutput D l q.1 q.2 := by
  let := (D.steps true l).order
  have := s.levelNeZero hs true l.castSucc
  have := s.levelNeZero hs true l.succ
  obtain ⟨-, -, hsteps, -⟩ := hE.1.2.2.2.2.2.2.1 true
  obtain ⟨hd, -⟩ := hsteps l
  have h := ReplayAsm.measurable_runState_word (d := (D.steps true l).data) hd.normalized
  have h1 : Measurable fun q : StepInput s hs l × StepDraw D l =>
      (((q.1.1, q.2.1.1.1), q.2.1.1.2) : State (s.grid hs true l).X (s.grid hs true l).Y s.n ×
        (D.steps true l).data.Word) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have h2 : Measurable fun q : StepInput s hs l × StepDraw D l =>
      (((q.1.2, q.2.1.2.1), q.2.1.2.2) : State (s.grid hs true l).X (s.grid hs true l).Y s.n ×
        (D.steps true l).data.Word) :=
    ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have h3 := measurable_snd.comp (h.comp h1)
  have h4 := measurable_snd.comp (h.comp h2)
  exact h3.prodMk h4

/-- A replay kernel gives no mass to outputs outside a null set of the reference law at the next
level, for almost every pair of inputs. -/
theorem kernel_null (hr : r.Valid) (hE : E.Valid r) (l : Fin s.J) {C : ℝ} {P : ℕ}
    {Cs : ℝ → ℝ} {K : Kernel (StepInput s hs l) (StepDraw D l)}
    (hK : IsReplayKernel r D l C P Cs K) (μ : Measure (StepInput s hs l))
    (h1 : μ.map Prod.fst ≪ E.P.map (Cal.Run.v l.castSucc))
    (h2 : μ.map Prod.snd ≪ E.P.map (Cal.Run.v l.castSucc))
    (N : Set (Cal.Level s true l.succ)) (hN : MeasurableSet N)
    (h0 : E.P.map (Cal.Run.v l.succ) N = 0) :
    ∀ᵐ v ∂μ, K v {z | (stepOutput D l v z).1 ∈ N} = 0 ∧
      K v {z | (stepOutput D l v z).2 ∈ N} = 0 := by
  let := (D.steps true l).order
  have := s.levelNeZero hs true l.castSucc
  have := s.levelNeZero hs true l.succ
  obtain ⟨-, -, hsteps, -⟩ := hE.1.2.2.2.2.2.2.1 true
  obtain ⟨hd, -⟩ := hsteps l
  have hf := forward_null hr hE l N hN h0
  have hsup := CalForwardStage.ae_levelSupport hE l.castSucc
  have hgood := hsup.and hf
  have hg1 := ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le hgood)
  have hg2 := ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hgood)
  have hrun := ReplayAsm.measurable_runState_word (d := (D.steps true l).data) hd.normalized
  filter_upwards [hg1, hg2] with v hv1 hv2
  have hc := (hK.2 v.1 v.2 hv1.1 hv2.1).1
  have hm : ∀ u : Config (s.grid hs true l).X s.n, MeasurableSet
      {w : Config (s.grid hs true l).Y s.n × (D.steps true l).data.Word |
        (runState (u, w.1) w.2.attempts).2 ∈ N} := by
    intro u
    have hsec : Measurable fun w : Config (s.grid hs true l).Y s.n × (D.steps true l).data.Word =>
        (((u, w.1), w.2) : State (s.grid hs true l).X (s.grid hs true l).Y s.n ×
          (D.steps true l).data.Word) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have h := measurable_snd.comp (hrun.comp hsec)
    exact h hN
  have hproj1 : Measurable fun z : StepDraw D l => z.1.1 := measurable_fst.comp measurable_fst
  have hproj2 : Measurable fun z : StepDraw D l => z.1.2 := measurable_snd.comp measurable_fst
  constructor
  · have h := hc.1
    rw [Measure.map_map measurable_fst measurable_fst] at h
    have h' := congrFun (congrArg DFunLike.coe h) {w : Config (s.grid hs true l).Y s.n ×
      (D.steps true l).data.Word | (runState (v.1, w.1) w.2.attempts).2 ∈ N}
    rw [Measure.map_apply (measurable_fst.comp measurable_fst) (hm v.1)] at h'
    exact h'.trans hv1.2
  · have h := hc.2
    rw [Measure.map_map measurable_snd measurable_fst] at h
    have h' := congrFun (congrArg DFunLike.coe h) {w : Config (s.grid hs true l).Y s.n ×
      (D.steps true l).data.Word | (runState (v.2, w.1) w.2.attempts).2 ∈ N}
    rw [Measure.map_apply (measurable_snd.comp measurable_fst) (hm v.2)] at h'
    exact h'.trans hv2.2

/-- The laws of the two runs at the level `k` are absolutely continuous with respect to the law
of the reference. -/
@[expose] def Dominated (E : Cal.Reference D true) (Q : Measure (DescentSample D))
    (k : Fin (s.J+1)) : Prop :=
  Q.map (fun ω => (ω.1 k).1) ≪ E.P.map (Cal.Run.v k) ∧
    Q.map (fun ω => (ω.1 k).2) ≪ E.P.map (Cal.Run.v k)

/-- The domination passes through a step. -/
theorem dominated_succ (hr : r.Valid) (hE : E.Valid r) (hQ : IsDescent D lo hi κ π Q)
    (l : Fin s.J) {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ} (hK : IsReplayKernel r D l C P Cs (κ l))
    (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi) (h : Dominated E Q l.castSucc) :
    Dominated E Q l.succ := by
  have : IsMarkovKernel (κ l) := hK.1
  let μ := Q.map (fun ω => ω.1 l.castSucc)
  have h1 : μ.map Prod.fst ≪ E.P.map (Cal.Run.v l.castSucc) := by
    rw [Measure.map_map measurable_fst (measurable_field _)]
    exact h.1
  have h2 : μ.map Prod.snd ≪ E.P.map (Cal.Run.v l.castSucc) := by
    rw [Measure.map_map measurable_snd (measurable_field _)]
    exact h.2
  have key : ∀ (p : FieldPair s l.succ → Cal.Level s true l.succ), Measurable p →
      ∀ N : Set (Cal.Level s true l.succ), MeasurableSet N →
      (∀ᵐ v ∂μ, κ l v {z | p (stepOutput D l v z) ∈ N} = 0) →
      Q.map (fun ω => p (ω.1 l.succ)) N = 0 := by
    intro p hp N hN hnull
    have hpo : Measurable fun q : DescentPast D l × StepDraw D l =>
        p (stepOutput D l (pastInput D l q.1) q.2) :=
      hp.comp ((measurable_stepOutput hE l).comp
        (((measurable_pastInput D l).comp measurable_fst).prodMk measurable_snd))
    let f : DescentPast D l → StepDraw D l → ℝ≥0∞ := fun q z =>
      N.indicator (fun _ => 1) (p (stepOutput D l (pastInput D l q) z))
    have hf : Measurable (Function.uncurry f) := (measurable_const.indicator hN).comp hpo
    have hmap : Measurable fun ω : DescentSample D => p (ω.1 l.succ) :=
      hp.comp (measurable_field _)
    rw [Measure.map_apply hmap hN, ← lintegral_indicator_one (hmap hN)]
    have he : ∫⁻ ω, (((fun ω : DescentSample D => p (ω.1 l.succ)) ⁻¹' N).indicator 1) ω ∂Q =
        ∫⁻ ω, f (descentPast D l ω) (ω.2 l) ∂Q := by
      refine lintegral_congr_ae ((hQ.2.2 l hl hh).2.mono fun ω hω => ?_)
      change N.indicator (fun _ => (1 : ℝ≥0∞)) (p (ω.1 l.succ)) =
        N.indicator (fun _ => 1) (p (stepOutput D l (ω.1 l.castSucc) (ω.2 l)))
      rw [hω]
    rw [he, lintegral_step hQ l hl hh f hf]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_of_ae_map (measurable_field l.castSucc).aemeasurable hnull] with ω hω
    have hz : Measurable fun z : StepDraw D l => p (stepOutput D l (ω.1 l.castSucc) z) :=
      hp.comp ((measurable_stepOutput hE l).comp (measurable_const.prodMk measurable_id))
    have hind := lintegral_indicator_one (μ := κ l (ω.1 l.castSucc)) (hz hN)
    exact hind.trans hω
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    exact key Prod.fst measurable_fst N hN
      ((kernel_null hr hE l hK μ h1 h2 N hN h0).mono fun _ h => h.1)
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    exact key Prod.snd measurable_snd N hN
      ((kernel_null hr hE l hK μ h1 h2 N hN h0).mono fun _ h => h.2)

end SigmaModel.TiltMarginChain
