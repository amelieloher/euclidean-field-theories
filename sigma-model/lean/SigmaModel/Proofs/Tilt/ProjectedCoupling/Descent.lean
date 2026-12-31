module

public import SigmaModel.Defs.Tilt.Descent
public import SigmaModel.Defs.Tilt.Reference
import SigmaModel.Proofs.Tilt.DescentRuns.Main
import SigmaModel.Proofs.Cal.TiltProjection.Proof
import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
import SigmaModel.Statements.Tilt.FailAssembly

/-!
# The two runs of a coupled descent

Support for `TiltProjectedCoupling` (P2:L5615–5621, L5668–5675): the joint laws of the fields of
each run between two levels, their supports, and integration of a single step against its replay
kernel.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- The reference run is the restart of its own law at any level. -/
theorem reference_restart (hE : E.Valid r) (w : Fin (s.J+1)) :
    E.restart w (E.P.map (Cal.Run.v w)) = E.P := by
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have : IsMarkovKernel (E.givenV w) := hE.2.2.2.1.2.2.2.2.2.2.1 w
  have hm := CalForwardStage.measurable_v (s := s) (ref := true) w
  have h := congrArg Measure.snd (hE.2.2.2.2.2.1.2.2.1 w)
  have hpair : Measurable (fun z : Cal.Run s true => (z.v w, z)) := hm.prodMk measurable_id
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd hpair] at h
  exact h.symm.trans Measure.map_id

theorem measurableSet_levelSupport (t : Tests) (w : Fin (s.J+1)) :
    MeasurableSet (Cal.levelSupport D t true w) :=
  isClosed_closure.measurableSet

/-- The level `i` fields of a coupling of `U_i` with the reference. -/
theorem coupling_fields {i : Fin (s.J+1)} {T : Measure (Cal.Run s true)}
    {π₀ : Measure (Cal.Run s true × Cal.Run s true)}
    (hπ₀ : Bg.IsCoupling (E.Uk i T) E.P π₀) :
    Bg.IsCoupling ((E.Uk i T).map (Cal.Run.v i)) (E.P.map (Cal.Run.v i))
      (π₀.map (Prod.map (Cal.Run.v i) (Cal.Run.v i))) := by
  have hm := CalForwardStage.measurable_v (s := s) (ref := true) i
  have hmm := hm.prodMap hm
  constructor
  · rw [Measure.map_map measurable_fst hmm, ← hπ₀.1, Measure.map_map hm measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hmm, ← hπ₀.2, Measure.map_map hm measurable_snd]
    rfl

section descent

variable {Pm : Measure (RecordedRun D)} {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
  {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
  {i t : Fin (s.J+1)} {T : Measure (Cal.Run s true)}
  {π : Measure (FieldPair s i)} {Q : Measure (DescentSample D)}

/-- The fields of the two runs between the levels `i` and `t`. -/
theorem fields_law (hr : r.Valid) (hE : E.Valid r) (hPm : IsRecorded r E Pm)
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l)) (hit : i ≤ t) [IsProbabilityMeasure T]
    (hT : T ≪ E.P)
    (hπ : Bg.IsCoupling ((E.Uk i T).map (Cal.Run.v i)) (E.P.map (Cal.Run.v i)) π)
    (hQ : IsDescent D i t κ π Q) :
    Q.map (fun ω (m : LevelsIn s i t) => (ω.1 m.val).1) =
        (E.Uk i T).map (fun z (m : LevelsIn s i t) => Cal.Run.v m.val z) ∧
      Q.map (fun ω (m : LevelsIn s i t) => (ω.1 m.val).2) =
        E.P.map (fun z (m : LevelsIn s i t) => Cal.Run.v m.val z) := by
  obtain ⟨hrun, hfirst, hsecond, h⟩ :=
    TiltDescentRuns.proof r hr s hs D E hE Pm hPm C P Cs κ hκ i i t le_rfl hit
  obtain ⟨h1, h2⟩ := h T hT π hπ Q hQ
  have hf : Measurable fun (z : Cal.Run s true) (m : LevelsIn s i t) => Cal.Run.v m.val z :=
    Measurable.of_eval fun m => CalForwardStage.measurable_v (s := s) (ref := true) m.val
  obtain ⟨_, _, _, _, h5, h6⟩ := CalTiltProjection.proof r s hs D E hE T inferInstance hT i
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) i
  have : IsProbabilityMeasure (E.T0 T) :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT i).1
  have : IsProbabilityMeasure ((E.T0 T).map (Cal.Run.v i)) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hac : (E.T0 T).map (Cal.Run.v i) ≪ E.P.map (Cal.Run.v i) :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT i).2.2.1.map hv
  constructor
  · have h := congrArg (Measure.map Prod.fst) h1
    rw [Measure.map_map measurable_fst hfirst, Measure.map_map measurable_fst hrun] at h
    refine h.trans ?_
    rw [← Tilt.FailAsm.recordedLift_fst r E hE Pm hPm i T hac,
      Measure.map_map hf measurable_fst]
    rfl
  · have h := congrArg (Measure.map Prod.fst) h2
    rw [Measure.map_map measurable_fst hsecond, Measure.map_map measurable_fst hrun] at h
    refine h.trans ?_
    rw [← hPm.2.1, Measure.map_map hf measurable_fst]
    rfl

/-- A test of the fields of two levels of the first run is a test of `U_i`; of the second run,
of the reference. -/
theorem lintegral_fields (hr : r.Valid) (hE : E.Valid r) (hPm : IsRecorded r E Pm)
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l)) (hit : i ≤ t) [IsProbabilityMeasure T]
    (hT : T ≪ E.P)
    (hπ : Bg.IsCoupling ((E.Uk i T).map (Cal.Run.v i)) (E.P.map (Cal.Run.v i)) π)
    (hQ : IsDescent D i t κ π Q) (m m' : Fin (s.J+1)) (hm : i ≤ m ∧ m ≤ t)
    (hm' : i ≤ m' ∧ m' ≤ t) (F : Cal.Level s true m × Cal.Level s true m' → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ ω, F ((ω.1 m).1, (ω.1 m').1) ∂Q) =
        (∫⁻ z, F (Cal.Run.v m z, Cal.Run.v m' z) ∂E.Uk i T) ∧
      (∫⁻ ω, F ((ω.1 m).2, (ω.1 m').2) ∂Q) =
        ∫⁻ z, F (Cal.Run.v m z, Cal.Run.v m' z) ∂E.P := by
  have h := fields_law hr hE hPm hκ hit hT hπ hQ
  obtain ⟨G, hG⟩ : ∃ G : ((j : LevelsIn s i t) → Cal.Level s true j.val) → ℝ≥0∞,
      G = fun f => F (f ⟨m, hm⟩, f ⟨m', hm'⟩) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact hF.comp ((measurable_pi_apply (⟨m, hm⟩ : LevelsIn s i t)).prodMk
      (measurable_pi_apply (⟨m', hm'⟩ : LevelsIn s i t)))
  have hf : Measurable fun (z : Cal.Run s true) (j : LevelsIn s i t) => Cal.Run.v j.val z :=
    Measurable.of_eval fun j => CalForwardStage.measurable_v (s := s) (ref := true) j.val
  have hlev : ∀ k : Fin (s.J+1), Measurable fun ω : DescentSample D => ω.1 k := fun k =>
    (measurable_pi_apply (X := FieldPair s) k).comp measurable_fst
  have hf1 : Measurable fun (ω : DescentSample D) (j : LevelsIn s i t) => (ω.1 j.val).1 :=
    Measurable.of_eval fun j => (hlev j.val).fst
  have hf2 : Measurable fun (ω : DescentSample D) (j : LevelsIn s i t) => (ω.1 j.val).2 :=
    Measurable.of_eval fun j => (hlev j.val).snd
  constructor
  · have e := congrArg (fun μ => ∫⁻ x, G x ∂μ) h.1
    simp only [lintegral_map hGm hf1, lintegral_map hGm hf] at e
    simpa only [hG] using e
  · have e := congrArg (fun μ => ∫⁻ x, G x ∂μ) h.2
    simp only [lintegral_map hGm hf2, lintegral_map hGm hf] at e
    simpa only [hG] using e

/-- Both runs stay in the supports of the level laws. -/
theorem ae_support (hr : r.Valid) (hE : E.Valid r) (hPm : IsRecorded r E Pm)
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l)) (hit : i ≤ t) [IsProbabilityMeasure T]
    (hT : T ≪ E.P)
    (hπ : Bg.IsCoupling ((E.Uk i T).map (Cal.Run.v i)) (E.P.map (Cal.Run.v i)) π)
    (hQ : IsDescent D i t κ π Q) :
    ∀ᵐ ω ∂Q, ∀ m : Fin (s.J+1), i ≤ m → m ≤ t →
      (ω.1 m).1 ∈ Cal.levelSupport D r.t true m ∧
        (ω.1 m).2 ∈ Cal.levelSupport D r.t true m := by
  refine ae_all_iff.mpr fun m => ?_
  by_cases hm : i ≤ m ∧ m ≤ t
  swap
  · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hm
  have hv := CalForwardStage.measurable_v (s := s) (ref := true) m
  have hS := measurableSet_levelSupport (D := D) r.t m
  have hP : ∀ᵐ z ∂E.P, Cal.Run.v m z ∈ Cal.levelSupport D r.t true m :=
    ae_of_ae_map hv.aemeasurable (CalForwardStage.ae_levelSupport hE m)
  have hU : ∀ᵐ z ∂E.Uk i T, Cal.Run.v m z ∈ Cal.levelSupport D r.t true m :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT i).2.2.2.1.ae_le hP
  obtain ⟨F, hF⟩ : ∃ F : Cal.Level s true m × Cal.Level s true m → ℝ≥0∞,
      F = fun p => (Cal.levelSupport D r.t true m)ᶜ.indicator (fun _ => 1) p.1 := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact (measurable_const.indicator hS.compl).comp measurable_fst
  have h := lintegral_fields hr hE hPm hκ hit hT hπ hQ m m hm hm F hFm
  have hzero : ∀ μ : Measure (Cal.Run s true),
      (∀ᵐ z ∂μ, Cal.Run.v m z ∈ Cal.levelSupport D r.t true m) →
      (∫⁻ z, F (Cal.Run.v m z, Cal.Run.v m z) ∂μ) = 0 := by
    intro μ hμ
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hμ] with z hz
    rw [hF]
    exact Set.indicator_of_notMem (fun hc => (Set.mem_compl_iff _ _).mp hc hz) _
  have hlev : Measurable fun ω : DescentSample D => ω.1 m :=
    (measurable_pi_apply (X := FieldPair s) m).comp measurable_fst
  have hae : ∀ X : DescentSample D → Cal.Level s true m, Measurable X →
      (∫⁻ ω, F (X ω, X ω) ∂Q) = 0 →
      ∀ᵐ ω ∂Q, X ω ∈ Cal.levelSupport D r.t true m := by
    intro X hX h0
    have h1 := (lintegral_eq_zero_iff (hFm.comp (hX.prodMk hX))).mp h0
    filter_upwards [h1] with ω hω
    by_contra hc
    rw [hF] at hω
    exact one_ne_zero ((Set.indicator_of_mem (show X ω ∈ (Cal.levelSupport D r.t true m)ᶜ from
      hc) (fun _ => (1:ℝ≥0∞))).symm.trans hω)
  have h1 := hae _ hlev.fst (h.1.trans (hzero _ hU))
  have h2 := hae _ hlev.snd (h.2.trans (hzero _ hP))
  filter_upwards [h1, h2] with ω a b _ _
  exact ⟨a, b⟩

/-- Integration of one step against its kernel. -/
theorem lintegral_step (hκm : ∀ l, IsMarkovKernel (κ l)) (hQ : IsDescent D i t κ π Q)
    (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t)
    (F : StepInput s hs l × StepDraw D l → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, F (ω.1 l.castSucc, ω.2 l) ∂Q) =
      ∫⁻ ω, ∫⁻ z, F (ω.1 l.castSucc, z) ∂κ l (ω.1 l.castSucc) ∂Q := by
  have := hκm l
  have := hQ.1
  have hpast : Measurable (descentPast D l) := by
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} =>
        (measurable_pi_apply (X := FieldPair s) k.val).comp measurable_fst
    · exact Measurable.of_eval fun m : {m : Fin s.J // m < l} =>
        (measurable_pi_apply (X := StepDraw D) m.val).comp measurable_snd
  have hdraw : Measurable fun ω : DescentSample D => ω.2 l :=
    (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd
  have : IsFiniteMeasure (Q.map (descentPast D l)) := Measure.isFiniteMeasure_map Q _
  have : SFinite (Q.map (descentPast D l)) :=
    @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)
  obtain ⟨G, hG⟩ : ∃ G : DescentPast D l × StepDraw D l → ℝ≥0∞,
      G = fun p => F (pastInput D l p.1, p.2) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact hF.comp (((measurable_pastInput D l).comp measurable_fst).prodMk measurable_snd)
  have e := congrArg (fun μ => ∫⁻ p, G p ∂μ) (hQ.2.2 l hil hlt).1
  rw [lintegral_map hGm (hpast.prodMk hdraw), Measure.lintegral_compProd hGm,
    lintegral_map hGm.lintegral_kernel_prod_right' hpast] at e
  simp only [hG, Kernel.comap_apply] at e
  exact e

/-- A measurable property which the kernel gives to every supported input holds along the
descent. -/
theorem ae_step (hκm : ∀ l, IsMarkovKernel (κ l)) (hQ : IsDescent D i t κ π Q)
    (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t)
    (S : Set (StepInput s hs l × StepDraw D l)) (hS : MeasurableSet S)
    (V : Set (Cal.Level s true l.castSucc))
    (hV : ∀ᵐ ω ∂Q, (ω.1 l.castSucc).1 ∈ V ∧ (ω.1 l.castSucc).2 ∈ V)
    (h : ∀ v ∈ V, ∀ v' ∈ V, ∀ᵐ z ∂κ l (v, v'), ((v, v'), z) ∈ S) :
    ∀ᵐ ω ∂Q, (ω.1 l.castSucc, ω.2 l) ∈ S := by
  have hm : Measurable fun ω : DescentSample D => (ω.1 l.castSucc, ω.2 l) :=
    ((measurable_pi_apply (X := FieldPair s) l.castSucc).comp measurable_fst).prodMk
      ((measurable_pi_apply (X := StepDraw D) l).comp measurable_snd)
  have hF : Measurable (Sᶜ.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator hS.compl
  have h0 : (∫⁻ ω, Sᶜ.indicator (fun _ => (1:ℝ≥0∞)) (ω.1 l.castSucc, ω.2 l) ∂Q) = 0 := by
    rw [lintegral_step hκm hQ l hil hlt _ hF]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hV] with ω hω
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h _ hω.1 _ hω.2] with z hz
    exact Set.indicator_of_notMem (fun hc => (Set.mem_compl_iff _ _).mp hc hz) _
  have h1 := (lintegral_eq_zero_iff (hF.comp hm)).mp h0
  filter_upwards [h1] with ω hω
  by_contra hc
  exact one_ne_zero ((Set.indicator_of_mem (show (ω.1 l.castSucc, ω.2 l) ∈ Sᶜ from hc)
    (fun _ => (1:ℝ≥0∞))).symm.trans hω)

end descent

end SigmaModel.TiltProjectedCoupling
