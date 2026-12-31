module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectedRegularity.Weighted
public import SigmaModel.Proofs.Hist.ObservationKernel.Input
public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# The projected average as a quotient of two integrals over the fine chart

Used for `GradProjectedRegularity` (P2:L3499–3503, L3553). The facts of
`GradObservationInput` that are used, and the identity

`∫ (∫ Φ(q, V) dπ(q, V)) dρ_V(q) = I(V)⁻¹ ∫_chart w(q, V) N_Φ(q, V) dq`,

where `ρ_V` is the residual law, `I` the regular factor, `w` the regular integrand without the
history partition and `N_Φ` the unnormalised history sum. With the centres replaced by any
measurable field the right side is measurable in the coarse field.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.GradProjectedRegularity

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
  (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))

/-- The regular integrand without the history partition, with the incoming energy `U` and the
centres `T`. -/
@[expose] noncomputable def wallWeight (U : Config g.X (d+1) → ℝ)
    (T : Config g.Y (d+1) → Config g.X (d+1))
    (q : Config g.X (d+1)) (V : Config g.Y (d+1)) : ℝ :=
  Real.exp (-D.b * (U q + g.Wzero D.φ q V + D.tests.Dres q (T V))) *
    ∏ x, D.tests.ξ (residualChord q (T V) x)

/-- The history sum of `Φ` with the unnormalised weights. -/
@[expose] noncomputable def histSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : State g.X g.Y (d+1) → h.Collection → E) (r : State g.X g.Y (d+1)) : E :=
  ∫ γ, h.weight ∅ r γ • Φ r γ ∂(h.weights ∅).reference

/-- What is used of `GradObservationInput`. -/
structure Facts : Prop where
  dim : 3 ≤ d+1
  coarse : 3 ≤ g.coarse
  valid : D.tests.Valid
  margin : 8 * D.tests.T < D.tests.τ ^ Compact.p
  energyGuard : ∀ (q : Config g.Y (d+1)) x,
    0 ≤ weightedEnergy D.tests.rate q x - D.tests.Ezero q x ∧
      weightedEnergy D.tests.rate q x - D.tests.Ezero q x < D.tests.T / 100
  bpos : 0 < D.b
  partition : D.Z = h.Z ∅
  finite : IsFiniteMeasure (h.weights ∅).reference
  weightMeas : Measurable (Function.uncurry (h.weights ∅).weight)
  undoMeas : Measurable (Function.uncurry (h.weights ∅).undo)
  nonneg : ∀ r ∈ h.chart, ∀ γ, 0 ≤ h.weight ∅ r γ
  integrable : ∀ r ∈ h.chart, Integrable (h.weight ∅ r) (h.weights ∅).reference
  one_le : ∀ r ∈ h.chart, 1 ≤ h.Z ∅ r
  chartEq : h.chart = {r | r.1 ∈ chart D.tests.τ}
  energySmooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  centreSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (normalizedExtension (fun V x => (D.centres V x : Amb (d+1))))
    (ambientChart (chart D.tests.τ))
  residual : ∀ V ∈ chart D.tests.τ, ∀ q, (∀ x, residualChord q (D.centres V) x ≤
    2 * D.tests.σ) → q ∈ chart (D.tests.τ / 4) ∧ ∀ Y, 1 / 2 < ‖g.mean D.φ q Y‖
  factorSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension
    (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z))
    (ambientChart (chart D.tests.τ))
  factorIntegrable : ∀ V ∈ chart D.tests.τ, IntegrableOn
    (fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V)
    (chart D.tests.τ) (productUnif g.X (d+1))
  factorPos : ∀ V ∈ chart D.tests.τ,
    0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V

variable {D h}

theorem facts_of_input (hd : 2 ≤ d) {θ : ℝ} {alloc : Allocation g} {C α c₀ cPath : ℝ}
    {P sStar : ℕ} (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar) :
    Facts D h ∧ RuleProperties h C P c₀ cPath ∧ RuleSmooth h C P := by
  obtain ⟨hleg, hbump, -, -, hb, hZ, hgf, hgc, hprop, hsm, -, -, hstep, hS⟩ := hin
  obtain ⟨-, -, -, hchart, -, -, henergy, hmean, -, -, -, hmargin, -⟩ := hstep
  have hn : 3 ≤ d+1 := by omega
  have ht : D.tests.Valid := hgc.1
  have hτ : 0 < D.tests.τ := ht.2.2.2.2.1
  have hfine : 3 ≤ g.fine := by
    obtain ⟨h3, hL, hle, -⟩ := hleg
    exact h3.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hle)
  have hC : 1 ≤ C := hprop.positive.1
  have hc₀ : 0 < c₀ := hprop.positive.2.2.1
  have hcP : 0 < cPath := hprop.positive.2.2.2
  have hb0 : 0 < h.b := zero_lt_one.trans_le hprop.positive.2.1
  have hmono : ambientChart (chart (R := g.coarse) (n := d+1) D.tests.τ) ⊆
      ambientChart (chart (2 * D.tests.τ)) := by
    rintro v ⟨hv, hm⟩
    exact ⟨hv, fun e => (hm e).trans (by linarith)⟩
  have hU := HistoryObservationKernel.smooth_incoming hn hfine D.φ D.tests ht h D.incoming.U
    hchart henergy hprop.energy.2 hmean
  obtain ⟨hfin, -, hw, hu, hpos, hat⟩ := HistoryNormalisation.proof (d+1) hn C P c₀ cPath hC
    hc₀ hcP g.coarse hleg.1 g.X g.Y g.TestLabel h hprop hsm ∅ MeasurableSet.empty
  obtain ⟨hIs, hI⟩ := HistoryRegularIntegral.proof (d+1) hn D.φ hbump D.tests ht C P c₀ cPath
    hC hc₀ hcP g hleg h hprop hsm hchart D.incoming.U D.centres D.tests.τ (D.tests.τ / 4) hτ
    (by positivity) (by linarith) hU (hS.mono hmono) hmargin
  rw [← hb, ← hZ] at hIs hI
  exact ⟨⟨hn, hleg.1, ht, hgc.2.1, hgc.2.2, hb ▸ hb0, hZ, hfin, hw, hu, hpos,
    fun r hr => (hat r hr).1, fun r hr => (hat r hr).2.1, hchart, hU, hS.mono hmono,
    hmargin, hIs, fun V hV => (hI V hV).1, fun V hV => (hI V hV).2.1⟩, hprop, hsm⟩

omit [LinearOrder g.TestLabel] in
theorem measurableSet_chartX (τ : ℝ) :
    MeasurableSet (chart τ : Set (Config g.X (d+1))) :=
  (CompactLaws.isOpen_chart τ).measurableSet

omit [LinearOrder g.TestLabel] in
theorem isProbabilityMeasure_fine (hn : 3 ≤ d+1) :
    IsProbabilityMeasure (productUnif g.X (d+1)) := by
  have := isProbabilityMeasure_sphUnif (n := d+1) (by omega)
  unfold productUnif
  infer_instance

theorem regularIntegrand_eq (F : Facts D h) (q : Config g.X (d+1)) (V : Config g.Y (d+1)) :
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V =
      wallWeight D D.incoming.U D.centres q V * h.Z ∅ (q, V) := by
  rw [F.partition]
  unfold Grid.regularIntegrand wallWeight
  ring

omit [LinearOrder g.TestLabel] in
theorem wallWeight_nonneg (U : Config g.X (d+1) → ℝ)
    (T : Config g.Y (d+1) → Config g.X (d+1)) (q : Config g.X (d+1))
    (V : Config g.Y (d+1)) : 0 ≤ wallWeight D U T q V := by
  refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => ?_)
  unfold Tests.ξ
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-! ### Measurability -/

theorem measurable_xi (F : Facts D h) : Measurable D.tests.ξ := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -⟩ := F.valid
  set S : Set ℝ := {r | r ^ 2 / 2 < 2 * D.tests.σ ^ 2} with hS
  have hSm : MeasurableSet S :=
    (isOpen_lt ((continuous_pow 2).div_const 2) continuous_const).measurableSet
  have hc : ContinuousOn (fun r : ℝ => Real.exp (-D.tests.wall (r ^ 2 / 2))) S :=
    Real.continuous_exp.comp_continuousOn
      ((hw.continuousOn.comp ((continuous_pow 2).div_const 2).continuousOn
        fun _ hr => hr).neg)
  have := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hSm
  refine (show D.tests.ξ = S.piecewise _ (fun _ => 0) from funext fun r => ?_) ▸ this
  simp only [Set.piecewise, hS, Set.mem_ofPred_eq, Tests.ξ]

private theorem measurable_hat {n : ℕ} : Measurable (hat : Amb n → Amb n) :=
  measurable_norm.inv.smul measurable_id

theorem measurable_wallWeight (F : Facts D h) {U : Config g.X (d+1) → ℝ}
    (hU : Measurable U) {T : Config g.Y (d+1) → Config g.X (d+1)} (hT : Measurable T) :
    Measurable (fun p : Config g.Y (d+1) × Config g.X (d+1) => wallWeight D U T p.2 p.1) := by
  have hres (x : g.X) : Measurable
      (fun p : Config g.Y (d+1) × Config g.X (d+1) => residualChord p.2 (T p.1) x) := by
    have h1 : Measurable fun p : Config g.Y (d+1) × Config g.X (d+1) => (p.2 x : Amb (d+1)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_snd)
    have h2 : Measurable fun p : Config g.Y (d+1) × Config g.X (d+1) =>
        (T p.1 x : Amb (d+1)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply x).comp (hT.comp measurable_fst))
    exact (h1.sub h2).norm
  have hnoise (Y : g.Y) : Measurable
      (fun p : Config g.Y (d+1) × Config g.X (d+1) => g.noiseChord D.φ p.2 p.1 Y) := by
    have h1 : Measurable fun p : Config g.Y (d+1) × Config g.X (d+1) => (p.1 Y : Amb (d+1)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply Y).comp measurable_fst)
    have h2 : Continuous fun q : Config g.X (d+1) => g.mean D.φ q Y := by
      unfold Grid.mean
      fun_prop
    exact (h1.sub (measurable_hat.comp (h2.measurable.comp measurable_snd))).norm
  have hW : Measurable
      (fun p : Config g.Y (d+1) × Config g.X (d+1) => g.Wzero D.φ p.2 p.1) :=
    Finset.measurable_fun_sum _ fun Y _ => ((hnoise Y).pow_const 2).div_const 2
  have hDres : Measurable
      (fun p : Config g.Y (d+1) × Config g.X (d+1) => D.tests.Dres p.2 (T p.1)) := by
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun x _ => ?_) _
    exact (CompactLaws.continuous_penalty D.tests.penProfile _).measurable.comp (hres x)
  refine (((hU.comp measurable_snd).add hW).add hDres).const_mul (-D.b) |>.exp |>.mul ?_
  exact Finset.measurable_fun_prod _ fun x _ => (measurable_xi F).comp (hres x)

/-- The incoming energy, set to zero outside the fine chart. -/
@[expose] noncomputable def chartEnergy (D : ConditionalData g d) :
    Config g.X (d+1) → ℝ :=
  (chart D.tests.τ).indicator D.incoming.U

theorem measurable_chartEnergy (F : Facts D h) : Measurable (chartEnergy D) := by
  classical
  have hc : ContinuousOn D.incoming.U (chart D.tests.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension F.energySmooth.continuousOn
  exact hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
    (measurableSet_chartX _)

omit [LinearOrder g.TestLabel] in
theorem wallWeight_chartEnergy {T : Config g.Y (d+1) → Config g.X (d+1)}
    {q : Config g.X (d+1)} {V : Config g.Y (d+1)} (hq : q ∈ chart D.tests.τ)
    (hT : T V = D.centres V) :
    wallWeight D (chartEnergy D) T q V = wallWeight D D.incoming.U D.centres q V := by
  unfold wallWeight chartEnergy
  rw [Set.indicator_of_mem hq, hT]

theorem measurable_weight_right (F : Facts D h) (r : State g.X g.Y (d+1)) :
    Measurable (h.weight ∅ r) :=
  F.weightMeas.comp (measurable_const.prodMk measurable_id)

theorem measurable_histSum (F : Facts D h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : State g.X g.Y (d+1) → h.Collection → E}
    (hΦ : StronglyMeasurable (Function.uncurry Φ)) : StronglyMeasurable (histSum h Φ) := by
  have := F.finite
  exact (F.weightMeas.stronglyMeasurable.smul hΦ).integral_prod_right'

theorem histSum_one (r : State g.X g.Y (d+1)) :
    histSum h (fun _ _ => (1 : ℝ)) r = h.Z ∅ r := by
  unfold histSum
  simp only [smul_eq_mul, mul_one]
  rfl

theorem measurable_partition (F : Facts D h) : Measurable (h.Z ∅) := by
  have h1 := measurable_histSum F (Φ := fun _ _ => (1 : ℝ)) stronglyMeasurable_const
  exact (show histSum h (fun _ _ => (1 : ℝ)) = h.Z ∅ from funext histSum_one) ▸ h1.measurable

/-- The average under the history law is the history sum over the partition function. -/
theorem integral_pi (F : Facts D h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : State g.X g.Y (d+1) → h.Collection → E) {r : State g.X g.Y (d+1)}
    (hr : r ∈ h.chart) : (∫ γ, Φ r γ ∂h.π ∅ r) = (h.Z ∅ r)⁻¹ • histSum h Φ r := by
  change ∫ γ, Φ r γ ∂((h.weights ∅).reference.withDensity
    fun γ => ENNReal.ofReal (h.weight ∅ r γ / h.Z ∅ r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_weight_right F r).div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), histSum, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  have h0 : 0 ≤ h.weight ∅ r γ / h.Z ∅ r :=
    div_nonneg (F.nonneg r hr γ) (zero_le_one.trans (F.one_le r hr))
  simp only [ENNReal.toReal_ofReal h0, smul_smul]
  rw [div_eq_inv_mul]

theorem mem_chart_state (F : Facts D h) {q : Config g.X (d+1)} (V : Config g.Y (d+1))
    (hq : q ∈ chart D.tests.τ) : (q, V) ∈ h.chart := by
  rw [F.chartEq]
  exact hq

/-- The average over the residual law and the history law (P2:L3553). -/
theorem integral_residual (F : Facts D h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : State g.X g.Y (d+1) → h.Collection → E)
    (V : Config g.Y (d+1)) :
    (∫ q, ∫ γ, Φ (q, V) γ ∂h.π ∅ (q, V) ∂compactResidual D V) =
      (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)⁻¹ •
        ∫ q in chart D.tests.τ, wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V)
          ∂productUnif g.X (d+1) := by
  set I := g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V with hI
  have hchart := measurableSet_chartX (g := g) (d := d) D.tests.τ
  have hpos : ∀ q ∈ chart D.tests.τ,
      0 ≤ g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V := by
    intro q hq
    rw [regularIntegrand_eq F]
    exact mul_nonneg (wallWeight_nonneg _ _ _ _)
      (zero_le_one.trans (F.one_le _ (mem_chart_state F V hq)))
  have hI0 : 0 ≤ I := setIntegral_nonneg hchart hpos
  have hm : AEMeasurable (fun q => ENNReal.ofReal
      (g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V / I))
      ((productUnif g.X (d+1)).restrict (chart D.tests.τ)) := by
    have h1 : Measurable fun q => wallWeight D (chartEnergy D) (fun _ => D.centres V) q V *
        h.Z ∅ (q, V) :=
      ((measurable_wallWeight F (measurable_chartEnergy F)
        (measurable_const (a := D.centres V))).comp
          (measurable_const.prodMk measurable_id)).mul
        ((measurable_partition F).comp (measurable_id.prodMk measurable_const))
    refine (h1.div_const I).ennreal_ofReal.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hchart] with q hq
    rw [regularIntegrand_eq F]
    unfold wallWeight chartEnergy
    rw [Set.indicator_of_mem hq]
  change ∫ q, ∫ γ, Φ (q, V) γ ∂h.π ∅ (q, V)
    ∂(((productUnif g.X (d+1)).restrict (chart D.tests.τ)).withDensity fun q =>
      ENNReal.ofReal
        (g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V / I)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hchart] with q hq
  have hr := mem_chart_state F V hq
  have hZ : h.Z ∅ (q, V) ≠ 0 := (zero_lt_one.trans_le (F.one_le _ hr)).ne'
  rw [ENNReal.toReal_ofReal (div_nonneg (hpos q hq) hI0), integral_pi F Φ hr, smul_smul,
    smul_smul, regularIntegrand_eq F]
  congr 1
  field_simp

/-- The quotient on the right side of `integral_residual`, with other energy and centres. -/
@[expose] noncomputable def quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (U : Config g.X (d+1) → ℝ) (T : Config g.Y (d+1) → Config g.X (d+1))
    (Φ : State g.X g.Y (d+1) → h.Collection → E) (V : Config g.Y (d+1)) : E :=
  (∫ q in chart D.tests.τ, wallWeight D U T q V * h.Z ∅ (q, V) ∂productUnif g.X (d+1))⁻¹ •
    ∫ q in chart D.tests.τ, wallWeight D U T q V • histSum h Φ (q, V) ∂productUnif g.X (d+1)

theorem measurable_quotient (F : Facts D h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Config g.Y (d+1) → Config g.X (d+1)} (hT : Measurable T)
    {Φ : State g.X g.Y (d+1) → h.Collection → E}
    (hΦ : StronglyMeasurable (Function.uncurry Φ)) :
    StronglyMeasurable (quotient D h (chartEnergy D) T Φ) := by
  have := isProbabilityMeasure_fine (g := g) F.dim
  have hw : Measurable
      (fun p : Config g.Y (d+1) × Config g.X (d+1) => wallWeight D (chartEnergy D) T p.2 p.1) :=
    measurable_wallWeight F (measurable_chartEnergy F) hT
  have hsw : Measurable
      (fun p : Config g.Y (d+1) × Config g.X (d+1) => ((p.2, p.1) : State g.X g.Y (d+1))) :=
    measurable_snd.prodMk measurable_fst
  have h1 : StronglyMeasurable (fun p : Config g.Y (d+1) × Config g.X (d+1) =>
      wallWeight D (chartEnergy D) T p.2 p.1 * h.Z ∅ (p.2, p.1)) :=
    (hw.mul ((measurable_partition F).comp hsw)).stronglyMeasurable
  have h2 : StronglyMeasurable (fun p : Config g.Y (d+1) × Config g.X (d+1) =>
      wallWeight D (chartEnergy D) T p.2 p.1 • histSum h Φ (p.2, p.1)) :=
    hw.stronglyMeasurable.smul ((measurable_histSum F hΦ).comp_measurable hsw)
  exact (h1.integral_prod_right'
    (ν := (productUnif g.X (d+1)).restrict (chart D.tests.τ))).measurable.inv.stronglyMeasurable
      |>.smul (h2.integral_prod_right'
        (ν := (productUnif g.X (d+1)).restrict (chart D.tests.τ)))

theorem quotient_chartEnergy (F : Facts D h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Config g.Y (d+1) → Config g.X (d+1)}
    (Φ : State g.X g.Y (d+1) → h.Collection → E) {V : Config g.Y (d+1)}
    (hT : T V = D.centres V) :
    quotient D h (chartEnergy D) T Φ V =
      (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)⁻¹ •
        ∫ q in chart D.tests.τ, wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V)
          ∂productUnif g.X (d+1) := by
  have hchart := measurableSet_chartX (g := g) (d := d) D.tests.τ
  unfold quotient Grid.regularFactor
  congr 1
  · congr 1
    refine setIntegral_congr_fun hchart fun q hq => ?_
    simp only [regularIntegrand_eq F, wallWeight_chartEnergy hq hT]
  · refine setIntegral_congr_fun hchart fun q hq => ?_
    simp only [wallWeight_chartEnergy hq hT]

end SigmaModel.GradProjectedRegularity

end
