module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Core
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Descent
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Fail
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Mix
public import SigmaModel.Statements.Geom.ShortRotation
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Noise
import SigmaModel.Proofs.Tilt.MeansStep
import SigmaModel.Proofs.Tilt.Chord.Locality
import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
import SigmaModel.Proofs.Hist.Interleaving.Main
import SigmaModel.Proofs.Hist.RunLaw.Mass
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The sample of the coupled descent and its almost sure facts

Support for `TiltProjectedCoupling` (P2:L5615–5647): the two runs below a uniform anchor as one
sample. Off the failure patches the outputs are the observations, the block means do not vanish,
and the second observation is a rotation of the first.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- The two runs below a uniform anchor of `G`. -/
@[expose] noncomputable def sample (r : Cal.Rules) (D : Chain s hs)
    (G : Finset (s.LevelSite true (Fin.last s.J))) : Sample hs (G × DescentSample D) where
  φ := r.φ
  V m z := (z.2.1 m).1
  V' m z := (z.2.1 m).2
  W l z y := letI := (D.steps true l).order; ((z.2.2 l).1.1.1 y : Amb s.n)
  W' l z y := letI := (D.steps true l).order; ((z.2.2 l).1.2.1 y : Amb s.n)
  Bad l z y := inPatch D l (z.2.2 l) y
  anchor z := z.1.val

private theorem measurable_level (m : Fin (s.J+1)) :
    Measurable fun ω : DescentSample D => ω.1 m :=
  (measurable_pi_apply (X := FieldPair s) m).comp measurable_fst

private theorem measurable_stepDraw (l : Fin s.J) :
    Measurable fun ω : DescentSample D => ω.2 l :=
  (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd

section measurability

variable (G : Finset (s.LevelSite true (Fin.last s.J))) [MeasurableSpace G]
  [MeasurableSingletonClass G]

theorem measurable_sample_V (m : Fin (s.J+1)) (a : Site 0 0) :
    Measurable fun z => ((sample r D G).V m z ((sample r D G).site m z a) : Amb s.n) :=
  measurable_mix fun x => by
    have h := (measurable_level (D := D) m).fst
    exact measurable_subtype_coe.comp
      ((measurable_pi_apply (placed s.L (s.J - m.val) x.val a : s.LevelSite true m)).comp h)

theorem measurable_sample_V' (m : Fin (s.J+1)) (a : Site 0 0) :
    Measurable fun z => ((sample r D G).V' m z ((sample r D G).site m z a) : Amb s.n) :=
  measurable_mix fun x => by
    have h := (measurable_level (D := D) m).snd
    exact measurable_subtype_coe.comp
      ((measurable_pi_apply (placed s.L (s.J - m.val) x.val a : s.LevelSite true m)).comp h)

theorem measurable_sample_W (l : Fin s.J) (a : Site 0 0) :
    Measurable fun z => (sample r D G).W l z ((sample r D G).site l.succ z a) :=
  measurable_mix fun x => by
    let := (D.steps true l).order
    have h := ((measurable_stepDraw (D := D) l).fst.fst).fst
    exact measurable_subtype_coe.comp
      ((measurable_pi_apply (placed s.L (s.J - l.succ.val) x.val a : s.LevelSite true l.succ)).comp
        h)

theorem measurable_sample_W' (l : Fin s.J) (a : Site 0 0) :
    Measurable fun z => (sample r D G).W' l z ((sample r D G).site l.succ z a) :=
  measurable_mix fun x => by
    let := (D.steps true l).order
    have h := ((measurable_stepDraw (D := D) l).fst.snd).fst
    exact measurable_subtype_coe.comp
      ((measurable_pi_apply (placed s.L (s.J - l.succ.val) x.val a : s.LevelSite true l.succ)).comp
        h)

end measurability

/-- The rotation of the noise, as two inequalities of the means and the observations. -/
@[expose] def RotationBounds (Cr : ℝ) (m m' w w' : Amb s.n) : Prop :=
  ‖Bg.spinProj (hat m) ((w' - hat m') - (w - hat m))‖ ≤
      Cr * ‖hat m - hat m'‖ * ‖w - hat m‖ * (‖w - hat m‖ + ‖hat m - hat m'‖) ∧
    ‖(w' - hat m') - (w - hat m)‖ ≤ ‖hat m - hat m'‖ * ‖w - hat m‖

/-- A rotation of the noise gives the two inequalities, P2:L5644–5647. -/
theorem rotationBounds_of_rotation {Cr : ℝ}
    (hCr : ∀ (u u' v w : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n),
      (∀ z, ‖O z‖ = ‖z‖) → O u = (u' : Amb s.n) →
      ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u' →
      (-1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) → O = Bg.shortestRotation u u') →
      let η := (w : Amb s.n) - (u : Amb s.n)
      let a := dist u u'
      ‖Bg.spinProj v ((O - ContinuousLinearMap.id ℝ (Amb s.n)) η)‖ ≤
        Cr * a * ‖η‖ * (‖η‖ + a + dist u v))
    (m m' : Amb s.n) (w w' u u' : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n)
    (hu : (u : Amb s.n) = hat m) (hu' : (u' : Amb s.n) = hat m') (hO : ∀ z, ‖O z‖ = ‖z‖)
    (hOu : O u = (u' : Amb s.n)) (hOn : ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u')
    (hOs : -1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) → O = Bg.shortestRotation u u')
    (hw : O w = (w' : Amb s.n)) : RotationBounds (s := s) Cr m m' w w' := by
  have e : (O - ContinuousLinearMap.id ℝ (Amb s.n)) ((w : Amb s.n) - u) =
      ((w' : Amb s.n) - hat m') - ((w : Amb s.n) - hat m) := by
    rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, hw, hOu, hu, hu']
  have ha : dist u u' = ‖hat m - hat m'‖ := by
    rw [Subtype.dist_eq, dist_eq_norm, hu, hu']
  constructor
  · have h := hCr u u' u w O hO hOu hOn hOs
    simp only [dist_self, add_zero] at h
    rw [e, ha, hu] at h
    exact h
  · rw [← e, ← ha, ← hu, ← hOn]
    exact (O - ContinuousLinearMap.id ℝ (Amb s.n)).le_opNorm _

theorem measurableSet_rotationBounds {Z : Type*} [MeasurableSpace Z] (Cr : ℝ)
    {m m' w w' : Z → Amb s.n} (hm : Measurable m) (hm' : Measurable m') (hw : Measurable w)
    (hw' : Measurable w') :
    MeasurableSet {z | RotationBounds (s := s) Cr (m z) (m' z) (w z) (w' z)} := by
  have hhat : ∀ {f : Z → Amb s.n}, Measurable f → Measurable fun z => hat (f z) := by
    intro f hf
    unfold hat
    exact hf.norm.inv.smul hf
  have h1 := hhat hm
  have h2 := hhat hm'
  have hv : Measurable fun z => (w' z - hat (m' z)) - (w z - hat (m z)) :=
    (hw'.sub h2).sub (hw.sub h1)
  have hp : Measurable fun z => Bg.spinProj (hat (m z))
      ((w' z - hat (m' z)) - (w z - hat (m z))) := by
    unfold Bg.spinProj
    exact hv.sub ((h1.inner (𝕜 := ℝ) hv).smul h1)
  have ha : Measurable fun z => ‖hat (m z) - hat (m' z)‖ := (h1.sub h2).norm
  have hη : Measurable fun z => ‖w z - hat (m z)‖ := (hw.sub h1).norm
  unfold RotationBounds
  refine (measurableSet_le hp.norm ?_).inter (measurableSet_le hv.norm (ha.mul hη))
  exact ((measurable_const.mul ha).mul hη).mul (hη.add ha)

/-- A word of a forward draw is a full valid word. -/
private theorem ae_word_of_forwardDraw {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
    (v : Config g.X n) (hnorm : ∀ j, (d.rules j).Normalized) :
    ∀ᵐ o ∂forwardDraw d φ t v, o.2.Valid ∧ o.2.1.1 = Finset.univ := by
  have : NeZero g.coarse := g.coarse_pos
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) :=
    Tilt.ReplayAsm.sFinite_wordReference (d := d) hnorm
  have hS : MeasurableSet (HistoryRunLaw.fullWords d) :=
    HistoryRunLaw.measurableSet_fullWords (d := d)
  have h : ∀ᵐ o ∂(g.noiseLaw φ t d.b v).prod
      (wordReference.restrict (HistoryRunLaw.fullWords d)), o.2 ∈ HistoryRunLaw.fullWords d :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS)
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact h

/-- What holds almost surely at the steps of the descent. -/
@[expose] def StepFacts (r : Cal.Rules) (D : Chain s hs) (Cr : ℝ) (l : Fin s.J)
    (ω : DescentSample D) : Prop :=
  letI := (D.steps true l).order
  (∀ y, ¬ inPatch D l (ω.2 l) y →
      (ω.1 l.succ).1 y = (ω.2 l).1.1.1 y ∧ (ω.1 l.succ).2 y = (ω.2 l).1.2.1 y) ∧
    ∀ y, (s.grid hs true l).mean r.φ (ω.1 l.castSucc).1 y ≠ 0 ∧
      (s.grid hs true l).mean r.φ (ω.1 l.castSucc).2 y ≠ 0 ∧
      RotationBounds (s := s) Cr ((s.grid hs true l).mean r.φ (ω.1 l.castSucc).1 y)
        ((s.grid hs true l).mean r.φ (ω.1 l.castSucc).2 y) ((ω.2 l).1.1.1 y)
        ((ω.2 l).1.2.1 y)

section steps

variable {C : ℝ} {P : ℕ} {Cs : ℝ → ℝ}
  {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
  {i t : Fin (s.J+1)} {π : Measure (FieldPair s i)} {Q : Measure (DescentSample D)}

/-- Off the failure patches a full valid word leaves the observation. -/
theorem output_eq_observation (hr : r.ChainInput D) (l : Fin s.J) (v : StepInput s hs l)
    (z : StepDraw D l)
    (hz : letI := (D.steps true l).order; z.1.1.2.Valid ∧ z.1.2.2.Valid)
    (y : (s.grid hs true l).Y) (hy : ¬ inPatch D l z y) :
    letI := (D.steps true l).order
    (stepOutput D l v z).1 y = z.1.1.1 y ∧ (stepOutput D l v z).2 y = z.1.2.1 y := by
  let := (D.steps true l).order
  obtain ⟨h1, -, h3, -⟩ := (hr.2.2.2.2.2.2.1 true).2.2.1 l
  have hobs : (D.steps true l).data.obsBlock = id := h3.2.1
  have key : ∀ (k : (D.steps true l).data.Word), k.Valid →
      (∀ j ∈ k.1.failures, j ∈ drawFailures (D.steps true l).data z) →
      ∀ u : Hist.State (s.grid hs true l).X (s.grid hs true l).Y s.n,
      (runState u k.attempts).2 y = u.2 y := by
    intro k hk hsub u
    refine TiltChord.observation_eq_of_no_failed_move k.attempts y (fun a ha hsome st mk => ?_) u
    have hf := hsub _ (HistoryInterleaving.mem_failures_of_isSome hk ha hsome)
    refine (h1.locality a.1).2.2.1 st mk y fun hm => hy ⟨a.1, hf, ?_⟩
    rw [← show (D.steps true l).data.obsBlock y = y from congrFun hobs y]
    exact (h1.locality a.1).1 hm
  exact ⟨key _ hz.1 (fun j hj => Finset.mem_union_left _ hj) _,
    key _ hz.2 (fun j hj => Finset.mem_union_right _ hj) _⟩

/-- The words of both runs are valid and the noise is rotated, along the descent. -/
theorem ae_step_draw (hr : r.ChainInput D) (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hQ : IsDescent D i t κ π Q) (Cr : ℝ)
    (hCr : ∀ (u u' v w : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n),
      (∀ z, ‖O z‖ = ‖z‖) → O u = (u' : Amb s.n) →
      ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u' →
      (-1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) → O = Bg.shortestRotation u u') →
      let η := (w : Amb s.n) - (u : Amb s.n)
      let a := dist u u'
      ‖Bg.spinProj v ((O - ContinuousLinearMap.id ℝ (Amb s.n)) η)‖ ≤
        Cr * a * ‖η‖ * (‖η‖ + a + dist u v))
    (l : Fin s.J) (hil : i ≤ l.castSucc) (hlt : l.succ ≤ t)
    (hsup : ∀ᵐ ω ∂Q, (ω.1 l.castSucc).1 ∈ Cal.levelSupport D r.t true l.castSucc ∧
      (ω.1 l.castSucc).2 ∈ Cal.levelSupport D r.t true l.castSucc) :
    letI := (D.steps true l).order
    ∀ᵐ ω ∂Q, ((ω.2 l).1.1.2.Valid ∧ (ω.2 l).1.2.2.Valid) ∧
      ∀ y, RotationBounds (s := s) Cr
        ((s.grid hs true l).mean r.φ (ω.1 l.castSucc).1 y)
        ((s.grid hs true l).mean r.φ (ω.1 l.castSucc).2 y) ((ω.2 l).1.1.1 y)
        ((ω.2 l).1.2.1 y) := by
  let := (D.steps true l).order
  obtain ⟨h1, -⟩ := (hr.2.2.2.2.2.2.1 true).2.2.1 l
  have : NeZero (s.grid hs true l).coarse := (s.grid hs true l).coarse_pos
  have hnorm := h1.normalized
  have hfull : MeasurableSet (HistoryRunLaw.fullWords (D.steps true l).data) :=
    HistoryRunLaw.measurableSet_fullWords (d := (D.steps true l).data)
  have hW : MeasurableSet {h : (D.steps true l).data.Word | h.Valid} :=
    MovesMixture.measurableSet_sigma_iff.mpr fun sh =>
      HistoryRunLaw.measurableSet_valid (d := (D.steps true l).data) sh
  have hmean : ∀ y, Measurable fun v : Config (s.grid hs true l).X s.n =>
      (s.grid hs true l).mean r.φ v y := by
    intro y
    unfold Grid.mean
    fun_prop
  have hobs : ∀ y : (s.grid hs true l).Y,
      Measurable fun w : Config (s.grid hs true l).Y s.n => (w y : Amb s.n) := fun y =>
    measurable_subtype_coe.comp (measurable_pi_apply y)
  obtain ⟨S, hS⟩ : ∃ S : Set (StepInput s hs l × StepDraw D l),
      S = {p | (p.2.1.1.2.Valid ∧ p.2.1.2.2.Valid) ∧
        ∀ y, RotationBounds (s := s) Cr ((s.grid hs true l).mean r.φ p.1.1 y)
          ((s.grid hs true l).mean r.φ p.1.2 y) (p.2.1.1.1 y) (p.2.1.2.1 y)} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have e : S = ((fun p : StepInput s hs l × StepDraw D l => p.2.1.1.2) ⁻¹' {h | h.Valid} ∩
        (fun p : StepInput s hs l × StepDraw D l => p.2.1.2.2) ⁻¹' {h | h.Valid}) ∩
        ⋂ y, {p : StepInput s hs l × StepDraw D l | RotationBounds (s := s) Cr
          ((s.grid hs true l).mean r.φ p.1.1 y) ((s.grid hs true l).mean r.φ p.1.2 y)
          (p.2.1.1.1 y) (p.2.1.2.1 y)} := by
      rw [hS]
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [e]
    have hfst : Measurable fun p : StepInput s hs l × StepDraw D l => p.2.1.1 :=
      measurable_snd.fst.fst
    have hsnd : Measurable fun p : StepInput s hs l × StepDraw D l => p.2.1.2 :=
      measurable_snd.fst.snd
    refine ((hfst.snd hW).inter (hsnd.snd hW)).inter (MeasurableSet.iInter fun y => ?_)
    exact measurableSet_rotationBounds Cr ((hmean y).comp measurable_fst.fst)
      ((hmean y).comp measurable_fst.snd) ((hobs y).comp hfst.fst) ((hobs y).comp hsnd.fst)
  have h := ae_step (fun l => (hκ l).1) hQ l hil hlt S hSm
    (Cal.levelSupport D r.t true l.castSucc) hsup fun v hv v' hv' => by
      obtain ⟨-, hk⟩ := hκ l
      obtain ⟨hcoup, -, hae⟩ := hk v v' hv hv'
      have hm1 : Measurable fun z : StepDraw D l => z.1.1 := measurable_fst.fst
      have hm2 : Measurable fun z : StepDraw D l => z.1.2 := measurable_fst.snd
      have w1 : ∀ᵐ z ∂κ l (v, v'), z.1.1.2.Valid := by
        have h0 := ae_word_of_forwardDraw (D.steps true l).data r.φ r.t v hnorm
        rw [← hcoup.1, Measure.map_map measurable_fst measurable_fst] at h0
        exact (ae_of_ae_map hm1.aemeasurable h0).mono fun z hz => hz.1
      have w2 : ∀ᵐ z ∂κ l (v, v'), z.1.2.2.Valid := by
        have h0 := ae_word_of_forwardDraw (D.steps true l).data r.φ r.t v' hnorm
        rw [← hcoup.2, Measure.map_map measurable_snd measurable_fst] at h0
        exact (ae_of_ae_map hm2.aemeasurable h0).mono fun z hz => hz.1
      filter_upwards [w1, w2, hae] with z a b c
      rw [hS]
      refine ⟨⟨a, b⟩, fun y => ?_⟩
      obtain ⟨u, u', O, hu, hu', hO, hOu, hOn, hOs, hOw⟩ := c.1 y
      exact rotationBounds_of_rotation (s := s) hCr _ _ _ _ u u' O hu hu' hO hOu hOn hOs hOw
  rw [hS] at h
  exact h

/-- All step facts hold at all steps between `i` and `t`, almost surely. -/
theorem ae_stepFacts (hr : r.ChainInput D) (hκ : ∀ l, IsReplayKernel r D l C P Cs (κ l))
    (hQ : IsDescent D i t κ π Q) (Cr : ℝ)
    (hCr : ∀ (u u' v w : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n),
      (∀ z, ‖O z‖ = ‖z‖) → O u = (u' : Amb s.n) →
      ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u' →
      (-1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) → O = Bg.shortestRotation u u') →
      let η := (w : Amb s.n) - (u : Amb s.n)
      let a := dist u u'
      ‖Bg.spinProj v ((O - ContinuousLinearMap.id ℝ (Amb s.n)) η)‖ ≤
        Cr * a * ‖η‖ * (‖η‖ + a + dist u v))
    (hsup : ∀ᵐ ω ∂Q, ∀ m : Fin (s.J+1), i ≤ m → m ≤ t →
      (ω.1 m).1 ∈ Cal.levelSupport D r.t true m ∧
        (ω.1 m).2 ∈ Cal.levelSupport D r.t true m) :
    ∀ᵐ ω ∂Q, ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → StepFacts r D Cr l ω := by
  refine ae_all_iff.mpr fun l => ?_
  by_cases hl : i ≤ l.castSucc ∧ l.succ ≤ t
  swap
  · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hl
  let := (D.steps true l).order
  have hsup' : ∀ᵐ ω ∂Q, (ω.1 l.castSucc).1 ∈ Cal.levelSupport D r.t true l.castSucc ∧
      (ω.1 l.castSucc).2 ∈ Cal.levelSupport D r.t true l.castSucc := by
    filter_upwards [hsup] with ω h
    exact h _ hl.1 ((Fin.castSucc_lt_succ).le.trans hl.2)
  filter_upwards [hsup', (hQ.2.2 l hl.1 hl.2).2,
    ae_step_draw hr hκ hQ Cr hCr l hl.1 hl.2 hsup'] with ω h1 h2 h3 _ _
  refine ⟨fun y hy => ?_, fun y => ?_⟩
  · rw [h2]
    exact output_eq_observation hr l _ _ h3.1 y hy
  · have hm : ∀ v ∈ Cal.levelSupport D r.t true l.castSucc,
        (s.grid hs true l).mean r.φ v y ≠ 0 := by
      intro v hv h0
      have h := Tilt.StepAsm.half_le_mean r hr l v hv y
      rw [h0, norm_zero] at h
      linarith
    exact ⟨hm _ h1.1, hm _ h1.2, h3.2 y⟩

end steps

end SigmaModel.TiltProjectedCoupling
