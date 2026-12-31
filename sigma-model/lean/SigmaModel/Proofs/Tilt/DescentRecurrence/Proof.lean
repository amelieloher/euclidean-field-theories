module

public import SigmaModel.Proofs.Tilt.DescentRecurrence.ForwardLaw
public import SigmaModel.Proofs.Tilt.PathSumAssembly.Anchor

/-!
# `TiltDescentRecurrence` (P2:L5668–5693, P2:L5713–5715)

The reference level laws control both marginals of the descent, so the replay recurrence
applies at every visited step.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Hist SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltDescentRecurrence

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

private theorem measurable_output (hE : E.Valid r) (l : Fin s.J) :
    Measurable (Function.uncurry (stepOutput D l)) := by
  let g := s.grid hs true l
  let := (D.steps true l).order
  let d := (D.steps true l).data
  obtain ⟨_, _, hsteps, _⟩ := hE.1.2.2.2.2.2.2.1 true
  have hrun := ReplayAsm.measurable_runState_word (d := d) (hsteps l).1.normalized
  have hfirst : Measurable fun p : StepInput s hs l × StepDraw D l =>
      (((p.1.1, p.2.1.1.1), p.2.1.1.2) : State g.X g.Y s.n × d.Word) := by fun_prop
  have hsecond : Measurable fun p : StepInput s hs l × StepDraw D l =>
      (((p.1.2, p.2.1.2.1), p.2.1.2.2) : State g.X g.Y s.n × d.Word) := by fun_prop
  exact (measurable_snd.comp (hrun.comp hfirst)).prodMk
    (measurable_snd.comp (hrun.comp hsecond))

private theorem ae_descent_step {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {lo hi : Fin (s.J+1)} {Q : Measure (DescentSample D)} {π : Measure (FieldPair s lo)}
    (hQ : IsDescent D lo hi κ π Q) {l : Fin s.J}
    (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
    {p : StepInput s hs l × StepDraw D l → Prop} (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ v ∂Q.map (fun ω => ω.1 l.castSucc), ∀ᵐ z ∂κ l v, p (v, z)) :
    ∀ᵐ ω ∂Q, p (ω.1 l.castSucc, ω.2 l) := by
  have hPast : Measurable (descentPast D l) :=
    (Measurable.of_eval fun k => PathSumAsm.measurable_field k.val).prodMk
      (Measurable.of_eval fun m => PathSumAsm.measurable_draw m.val)
  let K := (κ l).comap (pastInput D l) (measurable_pastInput D l)
  let pull := fun z : DescentPast D l × StepDraw D l => (pastInput D l z.1, z.2)
  have hpull : Measurable pull :=
    ((measurable_pastInput D l).comp measurable_fst).prodMk measurable_snd
  have hmap : (Q.map (descentPast D l)).map (pastInput D l) =
      Q.map (fun ω => ω.1 l.castSucc) :=
    Measure.map_map (measurable_pastInput D l) hPast
  have h' : ∀ᵐ v ∂(Q.map (descentPast D l)).map (pastInput D l),
      ∀ᵐ z ∂κ l v, p (v, z) := hmap.symm ▸ h
  have hcond : ∀ᵐ a ∂Q.map (descentPast D l), ∀ᵐ z ∂K a, p (pull (a, z)) :=
    ae_of_ae_map (measurable_pastInput D l).aemeasurable h'
  have hJoint : ∀ᵐ z ∂(Q.map (descentPast D l)) ⊗ₘ K, p (pull z) :=
    Measure.ae_compProd_of_ae_ae (hpull hp) hcond
  have hJoint' : ∀ᵐ z ∂Q.map (fun ω => (descentPast D l ω, ω.2 l)), p (pull z) :=
    ((hQ.2.2 l hl hh).1).symm ▸ hJoint
  exact ae_of_ae_map (hPast.prodMk (PathSumAsm.measurable_draw l)).aemeasurable hJoint'

private theorem restart_ac (hE : E.Valid r) (i : Fin (s.J+1))
    {μ : Measure (Cal.Level s true i)} (hμ : μ ≪ E.P.map (Cal.Run.v i)) :
    E.restart i μ ≪ E.P := by
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have : IsProbabilityMeasure (E.P.map (Cal.Run.v i)) :=
    (Measure.isProbabilityMeasure_map_iff (CalForwardStage.measurable_v _).aemeasurable).mpr
      inferInstance
  have : IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1 i
  have : SFinite μ := sFinite_of_absolutelyContinuous hμ
  have href : ((E.P.map (Cal.Run.v i)) ⊗ₘ E.givenV i).map Prod.snd = E.P := by
    rw [← hE.2.2.2.2.2.1.2.2.1 i]
    exact (Measure.map_map measurable_snd
      ((CalForwardStage.measurable_v i).prodMk measurable_id)).trans Measure.map_id
  have h := (hμ.compProd_left (E.givenV i)).map measurable_snd
  rw [href] at h
  change (μ ⊗ₘ E.givenV i).snd ≪ E.P at h
  rwa [Measure.snd_compProd] at h

private theorem tilt_ac (hE : E.Valid r) (k : Fin (s.J+1))
    {T : Measure (Cal.Run s true)} (hT : T ≪ E.P) : E.Uk k T ≪ E.P :=
  restart_ac hE k
    ((restart_ac hE (Fin.last s.J) (hT.map (CalForwardStage.measurable_v _))).map
      (CalForwardStage.measurable_v k))

private structure LevelMarginals (E : Cal.Reference D true)
    (Q : Measure (DescentSample D)) (i : Fin (s.J+1)) : Prop where
  first : Q.map (fun ω => (ω.1 i).1) ≪ E.P.map (Cal.Run.v i)
  second : Q.map (fun ω => (ω.1 i).2) ≪ E.P.map (Cal.Run.v i)

private theorem supported_inputs {Q : Measure (DescentSample D)} {l : Fin s.J}
    (hE : E.Valid r) (hm : LevelMarginals E Q l.castSucc) :
    ∀ᵐ v ∂Q.map (fun ω => ω.1 l.castSucc),
      v.1 ∈ Cal.levelSupport D r.t true l.castSucc ∧
      v.2 ∈ Cal.levelSupport D r.t true l.castSucc := by
  have hv := CalForwardStage.ae_levelSupport hE l.castSucc
  have hfield := PathSumAsm.measurable_field (D := D) l.castSucc
  have h1 := (Measure.map_map measurable_fst hfield).symm ▸ hm.first.ae_le hv
  have h2 := (Measure.map_map measurable_snd hfield).symm ▸ hm.second.ae_le hv
  exact (ae_of_ae_map measurable_fst.aemeasurable h1).and
    (ae_of_ae_map measurable_snd.aemeasurable h2)

private theorem next_fields_ae (hr : r.Valid) (hE : E.Valid r)
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {lo hi : Fin (s.J+1)} {Q : Measure (DescentSample D)} {π : Measure (FieldPair s lo)}
    (hQ : IsDescent D lo hi κ π Q) {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ} {l : Fin s.J}
    (hκ : IsReplayKernel r D l C P Cs (κ l)) (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
    (hm : LevelMarginals E Q l.castSucc)
    {A B : Set (Cal.Level s true l.succ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : ∀ᵐ V ∂E.P.map (Cal.Run.v l.succ), V ∈ A)
    (hb : ∀ᵐ V ∂E.P.map (Cal.Run.v l.succ), V ∈ B) :
    ∀ᵐ ω ∂Q, (ω.1 l.succ).1 ∈ A ∧ (ω.1 l.succ).2 ∈ B := by
  let := (D.steps true l).order
  let d := (D.steps true l).data
  let μ := Q.map (fun ω => ω.1 l.castSucc)
  let p := fun z : StepInput s hs l × StepDraw D l => stepOutput D l z.1 z.2 ∈ A ×ˢ B
  have hp : MeasurableSet {z | p z} := measurable_output hE l (hA.prod hB)
  have hfield := PathSumAsm.measurable_field (D := D) l.castSucc
  have hleft := hm.first.ae_le (reference_ae_forward hr hE l hA ha)
  have hright := hm.second.ae_le (reference_ae_forward hr hE l hB hb)
  have hleft' : ∀ᵐ v ∂μ, ∀ᵐ z ∂forwardDraw d r.φ r.t v.1,
      (runState (v.1, z.1) z.2.attempts).2 ∈ A :=
    ae_of_ae_map measurable_fst.aemeasurable
      ((Measure.map_map measurable_fst hfield).symm ▸ hleft)
  have hright' : ∀ᵐ v ∂μ, ∀ᵐ z ∂forwardDraw d r.φ r.t v.2,
      (runState (v.2, z.1) z.2.attempts).2 ∈ B :=
    ae_of_ae_map measurable_snd.aemeasurable
      ((Measure.map_map measurable_snd hfield).symm ▸ hright)
  have hnext : ∀ᵐ v ∂μ, ∀ᵐ z ∂κ l v, p (v, z) := by
    refine ((supported_inputs hE hm).and (hleft'.and hright')).mono ?_
    intro v ⟨hv, h1, h2⟩
    have hpair := (hκ.2 v.1 v.2 hv.1 hv.2).1
    have hproj1 : (κ l v).map (fun z => z.1.1) = forwardDraw d r.φ r.t v.1 :=
      (Measure.map_map measurable_fst measurable_fst).symm.trans hpair.1
    have hproj2 : (κ l v).map (fun z => z.1.2) = forwardDraw d r.φ r.t v.2 :=
      (Measure.map_map measurable_snd measurable_fst).symm.trans hpair.2
    have h1' := ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable (hproj1.symm ▸ h1)
    have h2' := ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable (hproj2.symm ▸ h2)
    exact h1'.and h2'
  filter_upwards [ae_descent_step hQ hl hh hp hnext, (hQ.2.2 l hl hh).2] with ω hω he
  rwa [he]

private theorem next_marginals (hr : r.Valid) (hE : E.Valid r)
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {lo hi : Fin (s.J+1)} {Q : Measure (DescentSample D)} {π : Measure (FieldPair s lo)}
    (hQ : IsDescent D lo hi κ π Q) {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ} {l : Fin s.J}
    (hκ : IsReplayKernel r D l C P Cs (κ l)) (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
    (hm : LevelMarginals E Q l.castSucc) : LevelMarginals E Q l.succ := by
  have hfield := PathSumAsm.measurable_field (D := D) l.succ
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have ha := next_fields_ae hr hE hQ hκ hl hh hm hA.compl MeasurableSet.univ
      (measure_eq_zero_iff_ae_notMem.mp h0) (ae_of_all _ fun _ => Set.mem_univ _)
    exact measure_eq_zero_iff_ae_notMem.mpr
      ((ae_map_iff (measurable_fst.comp hfield).aemeasurable hA.compl).mpr
        (ha.mono fun _ h => h.1))
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have ha := next_fields_ae hr hE hQ hκ hl hh hm MeasurableSet.univ hA.compl
      (ae_of_all _ fun _ => Set.mem_univ _) (measure_eq_zero_iff_ae_notMem.mp h0)
    exact measure_eq_zero_iff_ae_notMem.mpr
      ((ae_map_iff (measurable_snd.comp hfield).aemeasurable hA.compl).mpr
        (ha.mono fun _ h => h.2))

private theorem descent_marginals (hr : r.Valid) (hE : E.Valid r)
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {lo hi : Fin (s.J+1)} {Q : Measure (DescentSample D)} {π : Measure (FieldPair s lo)}
    (hQ : IsDescent D lo hi κ π Q) {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
    (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hlo : LevelMarginals E Q lo) (i : Fin (s.J+1)) :
    lo ≤ i → i ≤ hi → LevelMarginals E Q i := by
  induction i using Fin.induction with
  | zero =>
    intro h _
    have he : lo = 0 := le_antisymm h (Fin.zero_le lo)
    exact he ▸ hlo
  | succ l ih =>
    intro h hhi
    by_cases he : lo = l.succ
    · exact he ▸ hlo
    · have hlt : lo < l.succ := lt_of_le_of_ne h he
      have hle : lo ≤ l.castSucc := Nat.le_of_lt_succ hlt
      have hle' : l.castSucc ≤ l.succ := Nat.le_succ _
      exact next_marginals hr hE hQ (hκ l) hle hhi (ih hle (hle'.trans hhi))

private def outputRecurrence (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (l : Fin s.J)
    (z : StepInput s hs l × StepDraw D l) : Prop :=
  let g := s.grid hs true l
  letI := (D.steps true l).order
  let d := (D.steps true l).data
  let v := z.1
  let o := stepOutput D l v z.2
  ∀ y : g.Y, edist (o.1 y) (o.2 y) ≤
    ENNReal.ofReal (Real.sqrt (gain g φ v.1 y * gain g φ v.2 y)) *
      (∑ x, ENNReal.ofReal (g.Q φ y x) * edist (v.1 x) (v.2 x)) +
    ∑ A ∈ connectedTouching d y,
      if A ⊆ drawFailures d z.2 then
        ENNReal.ofReal (C^A.card*d.b^P) * z.2.2 A *
          ∑ x ∈ componentChildren d A, edist (v.1 x) (v.2 x)
      else 0

private theorem measurableSet_outputRecurrence (hE : E.Valid r)
    (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (l : Fin s.J) :
    MeasurableSet {z : StepInput s hs l × StepDraw D l | outputRecurrence φ C P l z} := by
  let g := s.grid hs true l
  let := (D.steps true l).order
  let d := (D.steps true l).data
  have hinput (x : g.X) : Measurable fun z : StepInput s hs l × StepDraw D l =>
      edist (z.1.1 x) (z.1.2 x) :=
    ((measurable_pi_apply x).comp measurable_fst.fst).edist
      ((measurable_pi_apply x).comp measurable_fst.snd)
  have hout := measurable_output hE l
  unfold outputRecurrence
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun y => measurableSet_le ?_ ?_
  · exact ((measurable_pi_apply y).comp hout.fst).edist
      ((measurable_pi_apply y).comp hout.snd)
  · refine Measurable.add (Measurable.mul ?_ ?_) (Finset.measurable_sum _ fun A _ => ?_)
    · have hg := measurable_gain (n := s.n) g φ y
      exact (((hg.comp measurable_fst.fst).mul (hg.comp measurable_fst.snd)).sqrt).ennreal_ofReal
    · exact Finset.measurable_sum _ fun x _ => measurable_const.mul (hinput x)
    · have hw : Measurable fun z : StepInput s hs l × StepDraw D l =>
          ((z.2.1.1.2, z.2.1.2.2) : d.Word × d.Word) := by fun_prop
      refine Measurable.ite ?_ (Measurable.mul ?_ ?_) measurable_const
      · have hfail : MeasurableSet {w : d.Word × d.Word |
            A ⊆ w.1.1.failures ∪ w.2.1.failures} := by
          convert ReplayAsm.measurableSet_failures (d := d) A
        exact hw hfail
      · exact measurable_const.mul ((measurable_pi_apply A).comp measurable_snd.snd)
      · exact Finset.measurable_sum _ fun x _ => hinput x

private theorem recurrence_ae (hE : E.Valid r)
    {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {lo hi : Fin (s.J+1)} {Q : Measure (DescentSample D)} {π : Measure (FieldPair s lo)}
    (hQ : IsDescent D lo hi κ π Q) {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ} {l : Fin s.J}
    (hκ : IsReplayKernel r D l C P Cs (κ l)) (hl : lo ≤ l.castSucc) (hh : l.succ ≤ hi)
    (hm : LevelMarginals E Q l.castSucc) :
    ∀ᵐ ω ∂Q, Recurrence r.φ C P ω l := by
  have hstep : ∀ᵐ v ∂Q.map (fun ω => ω.1 l.castSucc),
      ∀ᵐ z ∂κ l v, outputRecurrence r.φ C P l (v, z) :=
    (supported_inputs hE hm).mono fun v hv =>
      ((hκ.2 v.1 v.2 hv.1 hv.2).2.2).mono fun _ hz => hz.2
  have hevent := ae_descent_step hQ hl hh (measurableSet_outputRecurrence hE r.φ C P l) hstep
  filter_upwards [hevent, (hQ.2.2 l hl hh).2] with ω hω he
  unfold Recurrence chordAt
  rw [he]
  exact hω

end SigmaModel.TiltDescentRecurrence

namespace SigmaModel

open TiltDescentRecurrence in
/-- The chord recurrence holds almost surely at all steps of a coupled replay descent. -/
theorem TiltDescentRecurrence.proof : TiltDescentRecurrence.Stmt := by
  intro r hr s hs D E hE C P Cs κ hκ k lo hi _ _ T _ hT π hπ Q hQ
  have hfield := Tilt.PathSumAsm.measurable_field (D := D) lo
  have hbase : LevelMarginals E Q lo := by
    constructor
    · have hmap : Q.map (fun ω => (ω.1 lo).1) = (E.Uk k T).map (Cal.Run.v lo) :=
        (Measure.map_map measurable_fst hfield).symm.trans
          ((congrArg (Measure.map Prod.fst) hQ.2.1).trans hπ.1)
      exact hmap.symm ▸ (tilt_ac hE k hT).map (CalForwardStage.measurable_v lo)
    · have hmap : Q.map (fun ω => (ω.1 lo).2) = E.P.map (Cal.Run.v lo) :=
        (Measure.map_map measurable_snd hfield).symm.trans
          ((congrArg (Measure.map Prod.snd) hQ.2.1).trans hπ.2)
      exact hmap.absolutelyContinuous
  refine ae_all_iff.mpr fun l => ?_
  by_cases hl : l ∈ stepsIn s lo hi
  · obtain ⟨hlo, hhi⟩ := Tilt.PathSumAsm.mem_stepsIn.mp hl
    have hle : l.castSucc ≤ l.succ := Nat.le_succ _
    have hm := descent_marginals hr hE hQ hκ hbase l.castSucc hlo (hle.trans hhi)
    exact (recurrence_ae hE hQ (hκ l) hlo hhi hm).mono fun _ h _ => h
  · exact ae_of_all _ fun _ h => (hl h).elim

end SigmaModel
