module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.ScalarRelative.Support
public import SigmaModel.Proofs.Grad.HistoryCoupling.Undo
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments

/-!
# The first undoing of the cutoff in `CalScalarRelative`, P2:L5072–5080

The microscopic field differs from the field of level zero only if a history of the initial step
covers the site. By the history moments of the initial step this has probability at most
B exp(-c β), at every field of the closed support, hence after restarting at any level.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalScalarRelative

open Compact Stiff Cal Hist

/-- One history step undoes a fine spin with probability at most the first history moment. -/
theorem reverse_moved_le {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n} {C : ℝ}
    {P : ℕ} {c₀ cPath : ℝ} (hn : 3 ≤ n) (hR : 3 ≤ R) (hp : RuleProperties d C P c₀ cPath)
    (hsm : RuleSmooth d C P) (r₀ : State X Y n) (hr₀ : r₀ ∈ d.chart) {M : ℝ}
    (hM : ∀ x : Site R R, d.moment ∅ r₀ x 1 ≤ M) (y : X) :
    (d.weights ∅).reverse r₀ {q | q y ≠ r₀.1 y} ≤ ENNReal.ofReal M := by
  have hNorm := HistoryNormalisation.proof n hn C P c₀ cPath hp.positive.1 hp.positive.2.2.1
    hp.positive.2.2.2 R hR _ _ _ d hp hsm ∅ MeasurableSet.empty
  obtain ⟨-, -, hprob, hae⟩ := hNorm.2.2.2.2.2 r₀ hr₀
  have hund : Measurable ((d.weights ∅).undo r₀) := hNorm.2.2.2.1.comp measurable_prodMk_left
  have hS : MeasurableSet {q : Config X n | q y ≠ r₀.1 y} :=
    (measurableSet_eq_fun (measurable_pi_apply y) measurable_const).compl
  unfold HistoryWeights.reverse
  rw [Measure.map_apply hund hS]
  have := hprob
  exact (GradHistoryCoupling.measure_moved_le hp r₀ hae y).trans
    (ENNReal.ofReal_le_ofReal (hM _))

/-- The initial reverse kernel moves a given spin with exponentially small probability. -/
theorem initial_moved_le {r : Cal.Rules} (hr : r.Valid) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), b₀ ≤ s.β →
      ∀ E : Reference D true, E.Valid r → ∀ V ∈ levelSupport D r.t true 0,
      ∀ y : s.LevelSite true 0,
        E.reverse.initial V {q | q y ≠ V y} ≤ ENNReal.ofReal (B * Real.exp (-c * s.β)) := by
  have hvalid := hr
  unfold Rules.Valid at hvalid
  obtain ⟨hn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hα, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hCm, hcD, hcP, -⟩ := hvalid
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmom⟩ := HistoryMoments.proof r.n hn r.α hα r.Cmove r.Pmove
    r.cDrop r.cPath r.s₀ hCm hcD hcP 1 le_rfl
  refine ⟨B, c, b₀, hB, hc, hb₀, fun s hs D hβ E hE V hV y => ?_⟩
  have hCI := hE.1
  have hsn : s.n = r.n := hCI.1
  rw [← hsn] at hmom
  have : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  have : NeZero (s.sideAt true (0 : Fin (s.J+1))) := s.levelNeZero hs true 0
  let := (D.initial true).order
  let d := (D.initial true).data
  obtain ⟨-, hinit, -, -⟩ := hCI.2.2.2.2.2.2.1 true
  obtain ⟨hp, hsm, hstep, hb, -⟩ := hinit
  obtain ⟨radius, hin⟩ := hCI.2.2.2.2.2.2.2.2.2.2.2.2
  have hinc := (hin true).1.incoming
  have hR : 3 ≤ s.sideAt true 0 := hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _)
  have hchart : spinState V ∈ d.chart := by
    rw [hstep.2.2.1]
    exact Set.mem_univ _
  have hm := hmom (s.sideAt true 0) hR (s.LevelSite true 0) Empty (InitialLabel (s.sideAt true 0))
    d (by rw [hb]; exact hβ) hp hsm hinc ∅ MeasurableSet.empty (spinState V) hchart
  have hrev : E.reverse.initial V = (d.weights ∅).reverse (spinState V) :=
    hE.2.2.2.2.1.1 V hV
  rw [hrev, ← hb]
  exact reverse_moved_le hs.1 hR hp hsm (spinState V) hchart hm y

/-- After a restart at any level, the microscopic spin and the spin of level zero differ with
exponentially small probability. -/
theorem restart_moved_le {r : Cal.Rules} (hr : r.Valid) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), b₀ ≤ s.β →
      ∀ E : Reference D true, E.Valid r → ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
      Cal.Supported ν (levelSupport D r.t true w) → ∀ y : s.LevelSite true 0,
        E.restart w ν {z | z.q y ≠ z.v 0 y} ≤ ENNReal.ofReal (B * Real.exp (-c * s.β)) := by
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmove⟩ := initial_moved_le hr
  refine ⟨B, c, b₀, hB, hc, hb₀, fun s hs D hβ E hE w ν hν y => ?_⟩
  have := s.levelNeZero hs true 0
  have hM : E.Markov := hE.2.2.2.1
  have hL : E.LawEquations r.t := hE.2.2.2.2.2.1
  set δ : ℝ≥0∞ := ENNReal.ofReal (B * Real.exp (-c * s.β))
  set A : Set (Level s true 0 × Level s true 0) := {p | p.1 y ≠ p.2 y}
  have hA : MeasurableSet A := (measurableSet_eq_fun
    ((measurable_pi_apply y).comp measurable_fst)
    ((measurable_pi_apply y).comp measurable_snd)).compl
  have h0 : ∀ V ∈ levelSupport D r.t true 0, E.givenV 0 V {z | (z.q, z.v 0) ∈ A} ≤ δ := by
    intro V hV
    have hq : Measurable (Run.q : Run s true → Level s true 0) := measurable_fst.fst
    have hS : MeasurableSet {q : Level s true 0 | q y ≠ V y} :=
      (measurableSet_eq_fun (measurable_pi_apply y) measurable_const).compl
    have h1 : E.givenV 0 V {z | (z.q, z.v 0) ∈ A} ≤
        E.givenV 0 V (Run.q ⁻¹' {q | q y ≠ V y}) := by
      refine measure_mono_ae ?_
      filter_upwards [hL.2.2.2.1 0 V hV] with z hz hzA
      change z.q y ≠ V y
      rw [← hz.1]
      exact hzA
    refine h1.trans ?_
    rw [← Measure.map_apply hq hS, hL.2.2.2.2.1 V hV]
    exact hmove s hs D hβ E hE V hV y
  have hall := given_le_of_initial hE A hA h0 w
  have := hν.1
  change (E.givenV w ∘ₘ ν) {z | (z.q, z.v 0) ∈ A} ≤ δ
  have hmeas : MeasurableSet {z : Run s true | (z.q, z.v 0) ∈ A} :=
    (measurable_fst.fst.prodMk ((measurable_pi_apply _).comp measurable_fst.snd)) hA
  rw [Measure.bind_apply hmeas (Kernel.aemeasurable _)]
  refine (lintegral_mono_ae (g := fun _ => δ) ?_).trans ?_
  · filter_upwards [(ae_iff.mpr hν.2 : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true w)] with V hV
    exact hall V hV
  · rw [lintegral_const, measure_univ, mul_one]

/-- Two unit fields which differ with small probability are close in every moment. -/
theorem memLp_euclidLp_sub_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf1 : ∀ z, ‖f z‖ ≤ 1) (hg1 : ∀ z, ‖g z‖ ≤ 1) {T : Set Ω} (hT : MeasurableSet T)
    (hfg : ∀ z ∉ T, f z = g z) {δ : ℝ} (hδ : 0 ≤ δ) (hμ : μ T ≤ ENNReal.ofReal δ) :
    MemLp (fun z => f z - g z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z - g z) ≤ 2 * δ ^ (1 / (p : ℝ)) := by
  have hbound : ∀ z, ‖f z - g z‖ ≤ 2 := fun z =>
    (norm_sub_le _ _).trans (by linarith [hf1 z, hg1 z])
  have hmem : MemLp (fun z => f z - g z) (p : ℝ≥0∞) μ :=
    MemLp.of_bound (hf.sub hg) 2 (Filter.Eventually.of_forall hbound)
  refine ⟨hmem, ?_⟩
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le one_pos hp).ne'
  have h1 : eLpNorm (fun z => f z - g z) (p : ℝ≥0∞) μ ≤
      eLpNorm (T.indicator fun _ => (2 : ℝ)) (p : ℝ≥0∞) μ := by
    refine eLpNorm_mono_ae_real (hf.sub hg) (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      exact hbound z
    · rw [Set.indicator_of_notMem hz, hfg z hz, sub_self, norm_zero]
  rw [eLpNorm_indicator_const hT.nullMeasurableSet hp0 ENNReal.coe_ne_top,
    ENNReal.coe_toReal] at h1
  have h2 : ‖(2 : ℝ)‖ₑ * μ T ^ (1 / (p : ℝ)) ≤
      ENNReal.ofReal (2 * δ ^ (1 / (p : ℝ))) := by
    rw [ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_rpow_of_nonneg hδ (by positivity),
      Real.enorm_of_nonneg zero_le_two]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hμ (by positivity)) _
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg zero_le_two (Real.rpow_nonneg hδ _)) (h1.trans h2)

end SigmaModel.CalScalarRelative
