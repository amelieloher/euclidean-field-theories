module

public import SigmaModel.Proofs.Cal.ForwardStage.Draws

/-!
# CalForwardStage, P2:L4633–4640, L4646
The path bound for the full and restricted runs is used on each marginal of the requested
coupling. The reference laws identify the three marked stages and the terminal readout.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist

namespace SigmaModel.CalForwardStage

private def stageConstant (B C : ℝ) : ℝ := 2*B + 3*B*C + 8*C + 11

private theorem radius_budget {B C b : ℝ} {P rad : ℕ} (hB : 0 < B) (hC : 1 ≤ C) (hb : 1 ≤ b)
    (hrad : ⌈stageConstant B C * (1 + Real.log b)^P⌉₊ ≤ rad) :
    ∃ m : ℕ, B * logarithmic C P b ≤ m ∧
      m + 4 * ⌈logarithmic C P b⌉₊ ≤ rad ∧ (rad : ℝ) / 3 ≤ m := by
  let a := (1 + Real.log b)^P
  have ha : 1 ≤ a := one_le_pow₀ (by linarith [Real.log_nonneg hb])
  have ha0 : 0 ≤ a := by linarith
  have hbound : stageConstant B C * a ≤ rad :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hrad)
  have hcb : 0 ≤ C*a := mul_nonneg (by linarith) ha0
  have h1 : 3 * (B * (C*a)) ≤ rad := by
    unfold stageConstant at hbound
    nlinarith [mul_nonneg hB.le ha0]
  have h2 : 8 * (C*a + 1) ≤ rad := by
    unfold stageConstant at hbound
    nlinarith [mul_nonneg hB.le ha0, mul_nonneg (mul_nonneg hB.le (by linarith : 0 ≤ C)) ha0]
  have h3 : 3 ≤ rad := by
    exact_mod_cast (show (3 : ℝ) ≤ (rad : ℝ) by linarith)
  have hceil : (⌈logarithmic C P b⌉₊ : ℝ) < C*a + 1 := Nat.ceil_lt_add_one hcb
  have h4 : 8 * ⌈logarithmic C P b⌉₊ ≤ rad := by
    exact_mod_cast (show (8 : ℝ) * (⌈logarithmic C P b⌉₊ : ℝ) ≤ (rad : ℝ) by linarith)
  have hm : (rad : ℝ) / 3 ≤ (rad / 2 : ℕ) := by
    have hle : rad ≤ 3*(rad/2) := by omega
    have hc' : (rad : ℝ) ≤ 3 * ((rad / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  refine ⟨rad/2, ?_, by omega, hm⟩
  change B * (C * a) ≤ _
  linarith

private theorem budget_bound {B C c : ℝ} {m rad k : ℕ}
    (hB : 0 < B) (hC : 1 ≤ C) (hc : 0 < c) (hm : (rad : ℝ) / 3 ≤ m) :
    B * k * Real.exp (-c*m) ≤ stageConstant B C * k * Real.exp (-(c/3)*rad) / 2 := by
  have hK : 2*B ≤ stageConstant B C := by
    unfold stageConstant
    nlinarith
  have hExp : Real.exp (-c*m) ≤ Real.exp (-(c/3)*rad) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hM : B ≤ stageConstant B C / 2 := by linarith
  calc
    _ ≤ B * k * Real.exp (-(c/3)*rad) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ ≤ (stageConstant B C / 2) * k * Real.exp (-(c/3)*rad) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))
        (Real.exp_nonneg _)
    _ = _ := by ring

/-- One forward stage, from the named open inputs for omission, paths and the vertex spin law. -/
theorem proof_of (omission : CalOmissionMass.Stmt) (paths : CalFailurePaths.Stmt)
    (sampling : CalSamplingLaw.Stmt) : CalForwardStage.Stmt := by
  intro r hr
  have hn := hr.1
  have hvalid := hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hC, hc₀, hcPath, _⟩ := hvalid
  obtain ⟨B,c,b₀,hB,hc,hb₀,hpath⟩ :=
    paths r.n hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcPath
  obtain ⟨H,hH,hom⟩ := omission r hr
  let K := stageConstant B r.Cmove
  have hK : 0 < K := by
    have : 0 ≤ B * r.Cmove := mul_nonneg hB.le (by linarith)
    unfold K stageConstant
    linarith
  have oneStage {X Y J O V : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J] [MeasurableSpace V] {R : ℕ} [NeZero R] (hR : 3 ≤ R)
      {n : ℕ} (hne : n = r.n) {d : StepData X Y (Site R R) J n} (hb : b₀ ≤ d.b)
      (hd : RuleProperties d r.Cmove r.Pmove r.cDrop r.cPath)
      (hsm : RuleSmooth d r.Cmove r.Pmove) (ho : OmissionMass d)
      {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → V))}
      [IsProbabilityMeasure law] (L : StageDraw d pO law) :
      LocalStage d.block pO law K (c/3) ⌈K*(1+Real.log d.b)^r.Pmove⌉₊ := by
    subst n
    obtain ⟨G,hG,hGpath⟩ := hpath R hR X Y J d hb hd hsm ho
    have : IsProbabilityMeasure (law.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure d.input := L.prepare_law ▸
      (Measure.isProbabilityMeasure_map_iff L.prepare_measurable.aemeasurable).2 inferInstance
    have := seedLaw_probability d hd
    apply L.localStage hn hR hd hsm hG
    intro rad hrad
    obtain ⟨m,hm,hm₁,hm₂⟩ := radius_budget hB hC (hb₀.trans hb) hrad
    refine ⟨m,hm₁,fun A => ?_⟩
    let μ := d.input.map (fun z => (z,z))
    have hdiag : Measurable (fun z : State X Y r.n => (z,z)) :=
      measurable_id.prodMk measurable_id
    have hμ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hdiag.aemeasurable).2 inferInstance
    have hμ₁ : μ.map Prod.fst = d.input := by
      rw [show μ.map Prod.fst = d.input.map id from Measure.map_map measurable_fst hdiag,
        Measure.map_id]
    have hμ₂ : μ.map Prod.snd = d.input := by
      rw [show μ.map Prod.snd = d.input.map id from Measure.map_map measurable_snd hdiag,
        Measure.map_id]
    have hloc := hGpath Finset.univ (Cal.selectNear d A m) A m hm
      (fun j hj => iff_of_true (Finset.mem_univ j) hj) μ hμ hμ₁ hμ₂
    exact (diagonal_bad G A m _ hloc).trans (budget_bound hB hC hc hm₂)
  refine ⟨K,c/3,r.Pmove,hK,by positivity,max H b₀,hH.trans (le_max_left _ _),?_⟩
  intro s hs D hHs ref E hE
  have hn' := hE.1.1
  have hCI := hE.1
  have hclock := hCI.2.2.2.2.2.2.2.2.2.1
  have hb i hi : b₀ ≤ D.b (i : ℕ) :=
    ((le_max_right _ _).trans hHs).trans (hclock.2.2.1 i hi)
  have hR ref i hi := hs.2.2.2.2.2.2.2.2.1 ref i hi
  obtain ⟨hinit,hsteps,hend⟩ := hom s hs D ((le_max_left _ _).trans hHs) hCI ref
  obtain ⟨heq,hi,ho,ht⟩ := hCI.2.2.2.2.2.2.1 ref
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  refine ⟨?_, ?_, ?_⟩
  · let := s.levelNeZero hs ref 0
    let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    let := (D.initial ref).order
    let d := (D.initial ref).data
    obtain ⟨hh,hm,hstep,hb',_⟩ := hi
    obtain ⟨L⟩ := initial_stageDraw hE
    have hμ : IsProbabilityMeasure (E.P.map (fun z => (z.q,z.v 0))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_q.prodMk (measurable_v 0)).aemeasurable).2
        inferInstance
    have hβ : d.b = D.b 0 := hb'.trans heq.1.2.1.symm
    have hβ₀ : b₀ ≤ d.b := hβ ▸ hb 0 (Nat.zero_le _)
    have hstage := oneStage (hR ref 0 (Nat.zero_le _)) hn' hβ₀ hh hm hinit L
    rw [hstep.1, hβ] at hstage
    exact hstage
  · intro i
    let := (D.steps ref i).order
    let := s.levelNeZero hs ref i.succ
    let d := (D.steps ref i).data
    obtain ⟨hh,hm,hstep,_,hb',_⟩ := ho i
    obtain ⟨L⟩ := observation_stageDraw hr hE i
    have hμ : IsProbabilityMeasure (E.P.map (fun z => (z.v i.castSucc,z.v i.succ))) :=
      (Measure.isProbabilityMeasure_map_iff
        ((measurable_v i.castSucc).prodMk (measurable_v i.succ)).aemeasurable).2 inferInstance
    have hβ₀ : b₀ ≤ d.b := hb' ▸ hb i.val i.isLt.le
    have hstage := oneStage (hR ref i.succ.val (by omega)) hn' hβ₀ hh hm (hsteps i) L
    rw [hstep.1, hb'] at hstage
    exact hstage
  · let i := Fin.last s.J
    let := s.levelNeZero hs ref i
    let := (D.terminal ref).order
    let d := (D.terminal ref).data
    have hmesh : 3 ≤ s.sideAt ref i / s.mesh := by
      rw [hCI.2.2.1]
      exact hCI.2.2.2.2.2.1 ref i (by omega)
    have : NeZero (s.sideAt ref i / s.mesh) := ⟨by omega⟩
    obtain ⟨hh,hm,hstep,hb',_⟩ := ht
    obtain ⟨L⟩ := terminal_stageDraw sampling hr hE
    have hμ : IsProbabilityMeasure (E.P.map (fun z => (z.v i,z.ω))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_v i |>.prodMk measurable_ω).aemeasurable).2
        inferInstance
    have ha := hend E.appended hE.2.1 i
    have ha' : E.appended i = D.terminal ref := hE.2.1.1
    have hO : OmissionMass d := by
      simpa only [ha'] using ha
    have hβ₀ : b₀ ≤ d.b := hb' ▸ hb s.J le_rfl
    have hstage := oneStage (hR ref i.val (by omega)) hn' hβ₀ hh hm hO L
    rw [hstep.1, hb'] at hstage
    exact hstage

end SigmaModel.CalForwardStage

