module

public import SigmaModel.Proofs.Gap.GradHistory
public import SigmaModel.Proofs.Gap.FinalVariance.TotalVariance
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Hist.EndKernels.Omitted
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# The variance lost by the history mean of a terminal step, for `GapFinalVariance`
P2:L6181–6185. The law of the reconstructed spin is the compact law of the level, and the
terminal law is the law of the output of the history. Total variance identifies the loss with
the mean conditional variance, which the unit weight inequality of the history inverse bounds
by the removal cost.
-/

public section

open MeasureTheory

namespace SigmaModel.GapFinalVariance

open Compact Grad Hist HistEndKernels SigmaModel.CompactLaws

/-- The loss of variance of one terminal history step, given the unit weight variance
inequality `hinv` on its chart. -/
theorem terminal_step_variance {R n : ℕ} [NeZero R] [LinearOrder (Bond R)] (hn : 3 ≤ n)
    (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {p : StepData (Site R R) Empty (Site R R) (Bond R) n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath) (hp : RuleProperties p C P c₀ cPath)
    (hs : RuleSmooth p C P) {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep p t U a₂ cut)
    (hinv : ∀ r ∈ p.chart, ∀ F : p.Collection → ℂ, Measurable F → boundedTest F →
      (∫ γ, ‖F γ - ∫ η, F η ∂p.π ∅ r‖ ^ 2 ∂p.π ∅ r) ≤ 2 * p.form ∅ r (fun _ => 1) F)
    {f : Config (Site R R) n → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    let ν := terminalLaw t p.b U (fun q => p.Z ∅ (spinState q))
      (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅
    let loss := varL2 (compactLaw t p.b U) f - varL2 ν (fun q => historyMean p f (spinState q))
    0 ≤ loss ∧ loss ≤ 2 * ∫ q, historyRemoval p 1 none f (spinState q) ∂ν := by
  intro ν loss
  have hk := HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcp R hR hg p hp hs U a₂ cut
    hstep
  have hj := HistoryJointLaw.proof n hn C P c₀ cPath hC hc₀ hcp R hR (Site R R) Empty (Bond R)
    p hp hs
  have hw := weighted_of_normalisation HistoryNormalisation.proof hn hC hc₀ hcp hR hp hs
  have := hw.finite
  have hspin : Measurable (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
    measurable_id.prodMk measurable_const
  -- the reconstructed spin has the compact law
  have hu : Measurable (fun z : State (Site R R) Empty n × p.Collection =>
      (Collection.undo z.2 z.1).1) := hw.undo
  have hfull : Measurable (fun z : State (Site R R) Empty n × p.Collection =>
      Collection.undo z.2 z.1) := by
    have e : (fun z : State (Site R R) Empty n × p.Collection => Collection.undo z.2 z.1) =
        fun z => ((Collection.undo z.2 z.1).1, noObservation) :=
      funext fun z => Prod.ext rfl (Subsingleton.elim _ _)
    rw [e]
    exact hu.prodMk measurable_const
  have hmapu : p.jointLaw.map (fun z => (Collection.undo z.2 z.1).1) = compactLaw t p.b U := by
    rw [← hk.1, ← hj.2.2.1, Measure.map_map measurable_fst hfull]
    rfl
  have : IsFiniteMeasure p.jointLaw := by
    have : IsFiniteMeasure p.input := by unfold StepData.input; infer_instance
    have : IsFiniteMeasure (p.jointLaw.map fun z => Collection.undo z.2 z.1) := by
      rw [hj.2.2.1]; infer_instance
    exact Measure.isFiniteMeasure_of_map hfull.aemeasurable
  have : IsFiniteMeasure ν := by
    have e : p.jointLaw.map (fun z => z.1.1) = ν := hk.2.2.1
    rw [← e]; infer_instance
  -- the law of the run is the terminal law followed by the history law
  have hκ : Measurable (fun q => (p.weights ∅).joint (spinState q)) :=
    (HistoryObservationKernel.measurable_joint _ hw.measurable).comp hspin
  have hbind : (ν.bind fun q => (p.weights ∅).joint (spinState q)) = p.jointLaw := by
    rw [jointLaw_eq_omittedJoint]
    exact hk.2.2.2 ∅
  have hsec : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {G : State (Site R R) Empty n × p.Collection → E}, StronglyMeasurable G → ∀ q,
      ∫ z, G z ∂(p.weights ∅).joint (spinState q) =
        ∫ γ, G (spinState q, γ) ∂p.π ∅ (spinState q) := by
    intro E _ _ G hG q
    exact integral_map measurable_prodMk_left.aemeasurable hG.aestronglyMeasurable
  have hfub : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {G : State (Site R R) Empty n × p.Collection → E}, StronglyMeasurable G →
      ∀ B : ℝ, (∀ z, ‖G z‖ ≤ B) →
      ∫ z, G z ∂p.jointLaw = ∫ q, ∫ γ, G (spinState q, γ) ∂p.π ∅ (spinState q) ∂ν := by
    intro E _ _ G hG B hB
    have hi : Integrable G (ν.bind fun q => (p.weights ∅).joint (spinState q)) := by
      rw [hbind]
      exact Integrable.of_bound hG.aestronglyMeasurable B (.of_forall hB)
    rw [← hbind, Gap.integral_bind hκ hi]
    exact integral_congr_ae (.of_forall fun q => hsec hG q)
  have hmeas : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {G : State (Site R R) Empty n × p.Collection → E}, StronglyMeasurable G →
      StronglyMeasurable fun q => ∫ γ, G (spinState q, γ) ∂p.π ∅ (spinState q) := by
    intro E _ _ G hG
    rw [← funext (hsec hG)]
    exact hG.integral_kernel (κ := ⟨_, hκ⟩)
  -- the chart and the probability laws of the histories
  have hchart : ∀ᵐ q ∂ν, q ∈ chart t.τ := by
    have ho : MeasurableSet (chart t.τ : Set (Config (Site R R) n)) :=
      (isOpen_chart t.τ).measurableSet
    rw [ae_iff]
    change ν (chart t.τ)ᶜ = 0
    change (terminalLaw t p.b U _ _ ∅) (chart t.τ)ᶜ = 0
    unfold terminalLaw
    rw [withDensity_apply _ ho.compl]
    refine setLIntegral_eq_zero ho.compl fun q hq => ?_
    simp only [Set.mem_compl_iff] at hq
    simp [hq]
  have hmem : ∀ q ∈ chart t.τ, spinState q ∈ p.chart := by
    intro q hq
    rw [hstep.2.2.1]
    exact hq
  have hprob : ∀ q ∈ chart t.τ, IsProbabilityMeasure (p.π ∅ (spinState q)) := by
    intro q hq
    obtain ⟨hi, h0, hZ⟩ := hw.good _ (hmem q hq)
    refine ⟨?_⟩
    change ((p.weights ∅).reference.withDensity fun γ => ENNReal.ofReal
      ((p.weights ∅).weight (spinState q) γ / (p.weights ∅).Z (spinState q))) Set.univ = 1
    rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hi.div_const _) (.of_forall fun γ => div_nonneg (h0 γ) hZ.le), integral_div]
    change ENNReal.ofReal ((p.weights ∅).Z (spinState q) / (p.weights ∅).Z (spinState q)) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  -- the two variances
  set F : State (Site R R) Empty n × p.Collection → ℂ :=
    fun z => f (Collection.undo z.2 z.1).1
  have hFm : Measurable F := hf.comp hu
  set m : ℂ := ∫ q, f q ∂compactLaw t p.b U with hm
  have hG : StronglyMeasurable fun z => ‖F z - m‖ ^ 2 :=
    ((hFm.sub_const m).norm.pow_const 2).stronglyMeasurable
  have hGb : ∀ z, ‖(‖F z - m‖ ^ 2 : ℝ)‖ ≤ (M + ‖m‖) ^ 2 := by
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hM _) le_rfl)) 2
  have hmF : m = ∫ z, F z ∂p.jointLaw := by
    rw [hm, ← hmapu, integral_map hu.aemeasurable hf.aestronglyMeasurable]
  have hmg : (∫ q, historyMean p f (spinState q) ∂ν) = m := by
    rw [hmF, hfub hFm.stronglyMeasurable M fun _ => hM _]
    rfl
  have hV : varL2 (compactLaw t p.b U) f =
      ∫ q, ∫ γ, ‖F (spinState q, γ) - m‖ ^ 2 ∂p.π ∅ (spinState q) ∂ν := by
    rw [← hfub hG _ hGb]
    unfold varL2
    rw [← hm, ← hmapu, integral_map hu.aemeasurable
      ((hf.sub_const m).norm.pow_const 2).aestronglyMeasurable]
  have hVi : Integrable
      (fun q => ∫ γ, ‖F (spinState q, γ) - m‖ ^ 2 ∂p.π ∅ (spinState q)) ν := by
    refine Integrable.of_bound (hmeas hG).aestronglyMeasurable ((M + ‖m‖) ^ 2) ?_
    filter_upwards [hchart] with q hq
    have := hprob q hq
    refine (norm_integral_le_of_norm_le_const (.of_forall fun γ => hGb _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  -- the removal cost
  obtain ⟨hTm, B, hB⟩ := Gap.historyRemoval_facts (h := p) hw.finite hw.measurable hw.undo hf hM
    none (u := 1) (u' := 1) zero_le_one le_rfl
  have hTi : Integrable (fun q => historyRemoval p 1 none f (spinState q)) ν := by
    refine Integrable.of_bound (hTm.comp hspin).aestronglyMeasurable B ?_
    filter_upwards [hchart] with q hq
    obtain ⟨h0, -, h1⟩ := hB _ (hprob q hq)
    rw [Real.norm_of_nonneg h0]
    exact h1
  have key := variance_loss_bounds ν (fun q => p.π ∅ (spinState q))
    (fun q γ => F (spinState q, γ)) (C := M) (fun q γ => hM _) m
    (V := varL2 (compactLaw t p.b U) f)
    (W := varL2 ν (fun q => historyMean p f (spinState q)))
    hVi (hmeas hFm.stronglyMeasurable).aestronglyMeasurable hV
    (by unfold varL2; rw [hmg]; rfl)
    (T := fun q => 2 * historyRemoval p 1 none f (spinState q)) (hTi.const_mul 2) (by
      filter_upwards [hchart] with q hq
      have hFq : Measurable fun γ => F (spinState q, γ) := hFm.comp measurable_prodMk_left
      exact ⟨hprob q hq, hFq, hinv _ (hmem q hq) _ hFq
        ⟨max M 0, le_max_right _ _, fun γ => (hM _).trans (le_max_left _ _)⟩⟩)
  rw [integral_const_mul] at key
  exact key

end SigmaModel.GapFinalVariance
