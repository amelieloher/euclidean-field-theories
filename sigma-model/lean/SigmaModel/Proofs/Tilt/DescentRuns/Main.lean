module

public import SigmaModel.Proofs.Tilt.DescentRuns.Runs

/-!
# `TiltDescentRuns` (P2:L5615–5621): the laws of the two runs of a descent

The recorded reference and the recorded lift of `U_k` have the same forward draws, since the
weight of the lift is read from level `k ≤ lo` (`exists_experiments`). Induction on the level,
for both runs at once: the replay kernel may be used only when both fields are in the support.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

namespace TiltDescentRuns

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- What the induction uses of a recorded experiment `M`, with forward draw kernels `η`. -/
private structure Experiment (r : Cal.Rules) (D : Chain s hs) (lo : Fin (s.J+1))
    (M : Measure (RecordedRun D))
    (η : ∀ l : Fin s.J, Kernel (Cal.Level s true l.castSucc) (Record D l)) : Prop where
  sfin : SFinite M
  support : ∀ i, ∀ᵐ z ∂M, z.1.v i ∈ Cal.levelSupport D r.t true i
  coarse : ∀ l : Fin s.J, ∀ᵐ z ∂M, ((z.2 l).1.2 : Cal.Level s true l.succ) = z.1.v l.succ
  joint : ∀ l : Fin s.J, lo ≤ l.castSucc → ∃ hm : Measurable (fineInput D l),
    M.map (fun z => (finerRead D l z, z.2 l)) =
      M.map (finerRead D l) ⊗ₘ (η l).comap (fineInput D l) hm

private theorem measurableSet_support (D : Chain s hs) (t : Tests) (i : Fin (s.J+1)) :
    MeasurableSet (Cal.levelSupport D t true i) := by
  unfold Cal.levelSupport; exact isClosed_closure.measurableSet

/-- The lift of level `k` is absolutely continuous at level `k`. -/
private theorem lift_absolutelyContinuous {r : Cal.Rules} (E : Cal.Reference D true)
    (hE : E.Valid r) (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (k : Fin (s.J+1)) :
    (E.T0 T).map (Cal.Run.v k) ≪ E.P.map (Cal.Run.v k) ∧
      IsProbabilityMeasure ((E.T0 T).map (Cal.Run.v k)) := by
  obtain ⟨_, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
  have hlaw := hE.2.2.2.2.2.1.2.2.1
  have hv : ∀ i : Fin (s.J+1), Measurable (Cal.Run.v (ref := true) (s := s) i) :=
    fun i => FailAsm.measurable_v i
  have hEP : E.P = E.givenV (Fin.last s.J) ∘ₘ E.P.map (Cal.Run.v (Fin.last s.J)) := by
    have h := congrArg Measure.snd (hlaw (Fin.last s.J))
    rw [Measure.snd_compProd] at h
    have hsnd : (E.P.map fun r => (Cal.Run.v (Fin.last s.J) r, r)).snd = E.P :=
      (Measure.snd_map_prodMk (hv _) measurable_id).trans Measure.map_id
    exact hsnd.symm.trans h
  have hT0 : E.T0 T ≪ E.P := by
    rw [hEP]
    exact Measure.AbsolutelyContinuous.comp_right (hT.map (hv _)) _
  have hT0p : IsProbabilityMeasure (E.T0 T) := by
    have : IsProbabilityMeasure (T.map (Cal.Run.v (Fin.last s.J))) :=
      ⟨by rw [Measure.map_apply (hv _) MeasurableSet.univ]; simp⟩
    have := hG (Fin.last s.J)
    unfold Cal.Reference.T0 Cal.Reference.fromEnd Cal.Reference.restart
    infer_instance
  exact ⟨hT0.map (hv k), ⟨by rw [Measure.map_apply (hv k) MeasurableSet.univ]; simp⟩⟩

/-- The reference and the recorded lift of `U_k` are experiments with the same forward draws,
and the lift has the spins `U_k`. -/
private theorem exists_experiments {r : Cal.Rules} (E : Cal.Reference D true) (hE : E.Valid r)
    (P : Measure (RecordedRun D)) (hP : IsRecorded r E P) (T : Measure (Cal.Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) (k lo : Fin (s.J+1)) (hk : k ≤ lo) :
    ∃ η : ∀ l : Fin s.J, Kernel (Cal.Level s true l.castSucc) (Record D l),
      (∀ l, IsMarkovKernel (η l)) ∧
      (∀ l : Fin s.J, letI := (D.steps true l).order
        ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
          η l v = (forwardDraw (D.steps true l).data r.φ r.t v).map (drawRecord D l v)) ∧
      Experiment r D lo P η ∧ Experiment r D lo (recordedLift E P k T) η ∧
      (recordedLift E P k T).map Prod.fst = E.Uk k T := by
  have hPp := hP.1
  have hP' := hP
  obtain ⟨_, hPE, hrec⟩ := hP'
  have hsupp := hE.2.2.2.2.2.2.2.2.1
  have hv : ∀ i : Fin (s.J+1), Measurable (Cal.Run.v (ref := true) (s := s) i) :=
    fun i => FailAsm.measurable_v i
  obtain ⟨hac, hacp⟩ := lift_absolutelyContinuous E hE T hT k
  have hrec' : ∀ l : Fin s.J, Measurable fun z : RecordedRun D => z.2 l := fun l =>
    (measurable_pi_apply (X := fun l => Record D l) l).comp measurable_snd
  -- the recorded forward draws
  have hdata : ∀ l : Fin s.J, letI := (D.steps true l).order
      (∃ η : Kernel (Cal.Level s true l.castSucc) (Record D l), IsMarkovKernel η ∧
        (∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
          η v = (forwardDraw (D.steps true l).data r.φ r.t v).map (drawRecord D l v)) ∧
        ∃ hm : Measurable (fineInput D l),
          P.map (fun z => (finerRead D l z, z.2 l)) =
            P.map (finerRead D l) ⊗ₘ η.comap (fineInput D l) hm) ∧
      ∀ᵐ z ∂P, ((z.2 l).1.2 : Cal.Level s true l.succ) = z.1.v l.succ := by
    intro l
    let := (D.steps true l).order
    obtain ⟨_, _, _, hae, _, hQl⟩ := hrec l
    exact ⟨hQl, hae.mono fun z hz => hz.1⟩
  choose η hηm hηv hm hjoint using fun l => (hdata l).1
  have hcoarse := fun l => (hdata l).2
  have hsupport : ∀ i, ∀ᵐ z ∂P, z.1.v i ∈ Cal.levelSupport D r.t true i := by
    intro i
    have h : ∀ᵐ y ∂E.P.map (Cal.Run.v i), y ∈ Cal.levelSupport D r.t true i := hsupp i
    have h' := ae_of_ae_map (hv i).aemeasurable h
    rw [← hPE] at h'
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  -- the lift, with its density read from level `k`
  obtain ⟨w, hw⟩ : ∃ w : Cal.Level s true k → ℝ≥0∞,
      w = ((E.T0 T).map (Cal.Run.v k)).rnDeriv (E.P.map (Cal.Run.v k)) := ⟨_, rfl⟩
  have hwm : Measurable w := by rw [hw]; exact Measure.measurable_rnDeriv _ _
  obtain ⟨R, hR⟩ : ∃ R : Measure (RecordedRun D), R = P.withDensity fun z => w (z.1.v k) :=
    ⟨_, rfl⟩
  have hRlift : recordedLift E P k T = R := by rw [hR, hw]; rfl
  have hRP : R ≪ P := by rw [hR]; exact withDensity_absolutelyContinuous _ _
  have hRjoint : ∀ l : Fin s.J, lo ≤ l.castSucc →
      R.map (fun z => (finerRead D l z, z.2 l)) =
        R.map (finerRead D l) ⊗ₘ (η l).comap (fineInput D l) (hm l) := by
    intro l hl
    have := hηm l
    have hwf : Measurable fun x : Finer D l => w (x.1.2 ⟨k, hk.trans hl⟩) :=
      hwm.comp ((measurable_pi_apply
        (X := fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} => Cal.Level s true k.val)
        ⟨k, hk.trans hl⟩).comp (measurable_snd.comp measurable_fst))
    have e : R = P.withDensity fun z =>
        (fun x : Finer D l => w (x.1.2 ⟨k, hk.trans hl⟩)) (finerRead D l z) := hR
    rw [e]
    exact map_pair_withDensity (Ω := RecordedRun D) P (X := finerRead D l) (Z := fun z => z.2 l)
      (measurable_finerRead D l) (hrec' l) ((η l).comap (fineInput D l) (hm l)) (hjoint l)
      (w := fun x => w (x.1.2 ⟨k, hk.trans hl⟩)) hwf
  refine ⟨η, hηm, hηv, ⟨inferInstance, hsupport, hcoarse, fun l _ => ⟨hm l, hjoint l⟩⟩, ?_, ?_⟩
  · rw [hRlift]
    exact ⟨by rw [hR]; infer_instance, fun i => hRP.ae_le (hsupport i),
      fun l => hRP.ae_le (hcoarse l), fun l hl => ⟨hm l, hRjoint l hl⟩⟩
  · exact FailAsm.recordedLift_fst r E hE P hP k T hac

/-- A run which has the law of an experiment has its fields in the support. -/
private theorem Side.ae_support (S : Side D) {r : Cal.Rules} {lo i : Fin (s.J+1)}
    (hn : ∀ l, letI := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized)
    (Q : Measure (DescentSample D)) {M : Measure (RecordedRun D)}
    {η : ∀ l : Fin s.J, Kernel (Cal.Level s true l.castSucc) (Record D l)}
    (hM : Experiment r D lo M η) (hi : lo ≤ i)
    (h : Q.map (S.part lo i) = M.map (runPart D lo i)) :
    ∀ᵐ ω ∂Q, S.field ω i ∈ Cal.levelSupport D r.t true i := by
  have hread : Measurable fun x : RunPart D lo i => x.1 ⟨i, hi, le_rfl⟩ :=
    (measurable_pi_apply (X := fun k : LevelsIn s lo i => Cal.Level s true k.val)
      ⟨i, hi, le_rfl⟩).comp measurable_fst
  have h' := congrArg (Measure.map fun x : RunPart D lo i => x.1 ⟨i, hi, le_rfl⟩) h
  rw [Measure.map_map hread (S.measurable_part lo i hn),
    Measure.map_map hread (measurable_runPart D lo i)] at h'
  have h1 : Q.map (fun ω => S.field ω i) = M.map (fun z => z.1.v i) := h'
  have hv : Measurable fun z : RecordedRun D => z.1.v i :=
    (FailAsm.measurable_v i).comp measurable_fst
  have h2 : ∀ᵐ y ∂M.map (fun z => z.1.v i), y ∈ Cal.levelSupport D r.t true i :=
    (ae_map_iff hv.aemeasurable (measurableSet_support D r.t i)).2 (hM.support i)
  rw [← h1] at h2
  exact ae_of_ae_map (S.measurable_field i).aemeasurable h2

/-- On pairs of fields in the support, the record which a run makes from the replay draws is the
recorded forward draw. -/
private theorem Side.kernel_ae (S : Side D) {r : Cal.Rules} (l : Fin s.J)
    (hn : letI := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized)
    (Q : Measure (DescentSample D)) (κ : Kernel (StepInput s hs l) (StepDraw D l))
    (η : Kernel (Cal.Level s true l.castSucc) (Record D l))
    (hηv : letI := (D.steps true l).order
      ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
        η v = (forwardDraw (D.steps true l).data r.φ r.t v).map (drawRecord D l v))
    (hmarg : letI := (D.steps true l).order
      ∀ v : StepInput s hs l, v.1 ∈ Cal.levelSupport D r.t true l.castSucc →
        v.2 ∈ Cal.levelSupport D r.t true l.castSucc →
        S.pf l.castSucc v ∈ Cal.levelSupport D r.t true l.castSucc ∧
          (κ v).map (S.pd l) =
            forwardDraw (D.steps true l).data r.φ r.t (S.pf l.castSucc v))
    (s1 : ∀ᵐ ω ∂Q, (ω.1 l.castSucc).1 ∈ Cal.levelSupport D r.t true l.castSucc)
    (s2 : ∀ᵐ ω ∂Q, (ω.1 l.castSucc).2 ∈ Cal.levelSupport D r.t true l.castSucc) :
    ∀ᵐ p ∂Q.map (descentPast D l),
      (κ (pastInput D l p)).map
          (fun z => drawRecord D l (S.pf l.castSucc (pastInput D l p)) (S.pd l z)) =
        η (S.pf l.castSucc (pastInput D l p)) := by
  let := (D.steps true l).order
  have hcl := measurableSet_support D r.t l.castSucc
  have sp : ∀ᵐ p ∂Q.map (descentPast D l),
      (pastInput D l p).1 ∈ Cal.levelSupport D r.t true l.castSucc ∧
      (pastInput D l p).2 ∈ Cal.levelSupport D r.t true l.castSucc := by
    refine (ae_map_iff (measurable_descentPast D l).aemeasurable ?_).2 (s1.and s2)
    exact ((measurable_fst.comp (measurable_pastInput D l)) hcl).inter
      ((measurable_snd.comp (measurable_pastInput D l)) hcl)
  filter_upwards [sp] with p hp
  obtain ⟨hmem, hm⟩ := hmarg _ hp.1 hp.2
  have hf : Measurable fun w : Draw (D.steps true l).data =>
      drawRecord D l (S.pf l.castSucc (pastInput D l p)) w :=
    measurable_drawRecord D l hn _ _ measurable_const measurable_id
  refine (Measure.map_map hf (S.mpd l)).symm.trans ?_
  rw [hm]
  exact (hηv _ hmem).symm

/-- One level of the induction, for both runs. -/
private theorem step_both {r : Cal.Rules} {lo hi : Fin (s.J+1)} {C : ℝ} {P' : ℕ}
    {Cs : ℝ → ℝ} {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    (hκ : ∀ l, IsReplayKernel r D l C P' Cs (κ l))
    (hn : ∀ l, letI := (D.steps true l).order; ∀ j, ((D.steps true l).data.rules j).Normalized)
    {π : Measure (FieldPair s lo)} {Q : Measure (DescentSample D)}
    (hQ : IsDescent D lo hi κ π Q)
    {η : ∀ l : Fin s.J, Kernel (Cal.Level s true l.castSucc) (Record D l)}
    (hηm : ∀ l, IsMarkovKernel (η l))
    (hηv : ∀ l : Fin s.J, letI := (D.steps true l).order
      ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
        η l v = (forwardDraw (D.steps true l).data r.φ r.t v).map (drawRecord D l v))
    {M₁ M₂ : Measure (RecordedRun D)} (h₁ : Experiment r D lo M₁ η)
    (h₂ : Experiment r D lo M₂ η) (l : Fin s.J) (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
    (ih₁ : Q.map ((firstSide D).part lo l.castSucc) = M₁.map (runPart D lo l.castSucc))
    (ih₂ : Q.map ((secondSide D).part lo l.castSucc) = M₂.map (runPart D lo l.castSucc)) :
    Q.map ((firstSide D).part lo l.succ) = M₁.map (runPart D lo l.succ) ∧
      Q.map ((secondSide D).part lo l.succ) = M₂.map (runPart D lo l.succ) := by
  let := (D.steps true l).order
  have := hQ.1
  have := hηm l
  have := (hκ l).1
  have := h₁.sfin
  have := h₂.sfin
  obtain ⟨hjQ, hout⟩ := hQ.2.2 l hl hh
  have s1 := (firstSide D).ae_support hn Q h₁ hl ih₁
  have s2 := (secondSide D).ae_support hn Q h₂ hl ih₂
  have k1 := (firstSide D).kernel_ae (r := r) l (hn l) Q (κ l) (η l) (hηv l)
    (fun v hv1 hv2 => by
      refine ⟨hv1, ?_⟩
      have hc := ((hκ l).2 v.1 v.2 hv1 hv2).1.1
      rw [Measure.map_map measurable_fst measurable_fst] at hc
      exact hc) s1 s2
  have k2 := (secondSide D).kernel_ae (r := r) l (hn l) Q (κ l) (η l) (hηv l)
    (fun v hv1 hv2 => by
      refine ⟨hv2, ?_⟩
      have hc := ((hκ l).2 v.1 v.2 hv1 hv2).1.2
      rw [Measure.map_map measurable_snd measurable_fst] at hc
      exact hc) s1 s2
  obtain ⟨hm1, j1⟩ := h₁.joint l hl
  obtain ⟨hm2, j2⟩ := h₂.joint l hl
  exact ⟨(firstSide D).step lo l hl hn Q M₁ (κ l) hjQ hout (η l) k1 hm1 j1 (h₁.coarse l) ih₁,
    (secondSide D).step lo l hl hn Q M₂ (κ l) hjQ hout (η l) k2 hm2 j2 (h₂.coarse l) ih₂⟩

end TiltDescentRuns

open TiltDescentRuns in
/-- The two runs of a descent have the laws of the recorded lift of `U_k` and of the recorded
reference (P2:L5615–5621). -/
theorem TiltDescentRuns.proof : TiltDescentRuns.Stmt := by
  intro r _ s hs D E hE P hP C P' Cs κ hκ k lo hi hk hlohi
  have hn : ∀ l, letI := (D.steps true l).order
      ∀ j, ((D.steps true l).data.rules j).Normalized := fun l => by
    let := (D.steps true l).order
    obtain ⟨hprop, _⟩ := (hE.1.2.2.2.2.2.2.1 true).2.2.1 l
    exact hprop.normalized
  refine ⟨measurable_runPart D lo hi, (firstSide D).measurable_part lo hi hn,
    (secondSide D).measurable_part lo hi hn, ?_⟩
  intro T _ hT π hπ Q hQ
  obtain ⟨η, hηm, hηv, h₂, h₁, hfst⟩ := exists_experiments E hE P hP T hT k lo hk
  have hv : Measurable (Cal.Run.v (ref := true) (s := s) lo) := FailAsm.measurable_v lo
  have hfield : Measurable fun ω : DescentSample D => ω.1 lo :=
    (measurable_pi_apply (X := FieldPair s) lo).comp measurable_fst
  have hbase1 : Q.map ((firstSide D).part lo lo) =
      (recordedLift E P k T).map (runPart D lo lo) := by
    refine (firstSide D).base lo Q _ ?_
    have h : Q.map (fun ω => (firstSide D).field ω lo) = π.map Prod.fst := by
      rw [← hQ.2.1]
      exact (Measure.map_map measurable_fst hfield).symm
    rw [h, hπ.1, ← hfst, Measure.map_map hv measurable_fst]
    rfl
  have hbase2 : Q.map ((secondSide D).part lo lo) = P.map (runPart D lo lo) := by
    refine (secondSide D).base lo Q P ?_
    have h : Q.map (fun ω => (secondSide D).field ω lo) = π.map Prod.snd := by
      rw [← hQ.2.1]
      exact (Measure.map_map measurable_snd hfield).symm
    rw [h, hπ.2, ← hP.2.1, Measure.map_map hv measurable_fst]
    rfl
  have main : ∀ m : Fin (s.J+1), lo ≤ m → m ≤ hi →
      Q.map ((firstSide D).part lo m) = (recordedLift E P k T).map (runPart D lo m) ∧
      Q.map ((secondSide D).part lo m) = P.map (runPart D lo m) := by
    intro m
    induction m using Fin.induction with
    | zero =>
      intro h _
      obtain rfl : lo = 0 := le_antisymm h (Fin.zero_le _)
      exact ⟨hbase1, hbase2⟩
    | succ l ih =>
      intro h hh
      rcases h.eq_or_lt with rfl | hlt
      · exact ⟨hbase1, hbase2⟩
      have hl : lo ≤ l.castSucc := Fin.le_castSucc_iff.2 hlt
      obtain ⟨ih1, ih2⟩ := ih hl ((Fin.castSucc_lt_succ (i := l)).le.trans hh)
      exact step_both hκ hn hQ hηm hηv h₁ h₂ l hl hh ih1 ih2
  exact main hi hlohi le_rfl

end SigmaModel
