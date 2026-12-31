module

public import SigmaModel.Proofs.Cal.Support.Expectation
public import SigmaModel.Proofs.Hist.RegularFactor.Kernel
public import SigmaModel.Proofs.Hist.ObservationKernel.Input

/-!
# The reverse measure of an observation step, for `CalReverseStepSupport`, P2:L4654

At a coarse field of the chart the reverse measure integrates the reverse measures of the step over
the residual field. Its density is the restriction to unit spins of a kernel which is continuous in
the coarse and the fine field, also across the edge of the residual wall. Hence the reverse
expectations of continuous tests are continuous on every closed set of coarse fields on which the
cutoff energy stays below the output threshold.
-/

public section

namespace SigmaModel.CalReverseSupport

open MeasureTheory Set Filter Compact Hist CompactMinimumTools HistoryRegularIntegral
open scoped ENNReal Topology ProbabilityTheory

variable {g : Grid} {n : ℕ} {J : Type} [Fintype J] [LinearOrder J]

/-- An observation step together with the data of its regular integrand. -/
structure Observed (A : RegularData g n) (d : StepData g.X g.Y g.Y J n) : Prop where
  admitted : Admitted (R := g.coarse) d
  partition : A.Z = d.Z ∅
  chart_eq : d.chart = {r | r.1 ∈ chart A.t.τ}
  output_eq : d.output = {r | Ecut A.t.rate r.2 < 8 * A.t.T ∧
    ∀ x, residualChord r.1 (A.S r.2) x ≤ 2 * A.t.σ}

/-- The regular integrand at unit spins, extended by zero off the fine chart. -/
@[expose] noncomputable def unitKernel (A : RegularData g n) (V : Config g.Y n)
    (q : Config g.X n) : ℝ :=
  A.kernel (fun Y => (V Y : Amb n), fun x => (q x : Amb n))

variable {A : RegularData g n} {d : StepData g.X g.Y g.Y J n}

private theorem unitKernel_eq {V : Config g.Y n} (q : Config g.X n) :
    unitKernel A V q = (chart A.t.τ).indicator
      (fun p => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z p V) q := by
  have h := A.kernel_spin (fun Y => (V Y : Amb n)) (fun Y => spin_ne_zero (V Y)) q
  have hV : (fun Y => unitSpin (V Y : Amb n) (spin_ne_zero (V Y))) = V :=
    funext fun Y => Subtype.ext (hat_coe (V Y))
  rw [hV] at h
  exact h

private theorem continuousOn_unitKernel :
    ContinuousOn (fun p : Config g.Y n × Config g.X n => unitKernel A p.1 p.2)
      (chart A.ρ ×ˢ univ) := by
  have hc : Continuous fun p : Config g.Y n × Config g.X n =>
      ((fun Y => (p.1 Y : Amb n), fun x => (p.2 x : Amb n)) : Coarse g n × Fine g n) :=
    (continuous_pi fun Y => continuous_subtype_val.comp
      ((continuous_apply Y).comp continuous_fst)).prodMk
    (continuous_pi fun x => continuous_subtype_val.comp
      ((continuous_apply x).comp continuous_snd))
  refine A.kernel_smooth.continuousOn.comp hc.continuousOn fun p hp => ?_
  exact ⟨chart_ambient_coe _ hp.1, chart_ambient_coe _ (mem_univ _)⟩

private theorem continuous_unitKernel {V : Config g.Y n} (hV : V ∈ chart A.ρ) :
    Continuous (unitKernel A V) := by
  rw [← continuousOn_univ]
  exact continuousOn_unitKernel.comp (continuous_const.prodMk continuous_id).continuousOn
    fun q _ => ⟨hV, mem_univ _⟩

private theorem continuousOn_centres : ContinuousOn A.S (chart A.ρ) := by
  have hc : Continuous fun V : Config g.Y n => fun Y => (V Y : Amb n) :=
    continuous_pi fun Y => continuous_subtype_val.comp (continuous_apply Y)
  have h : ContinuousOn (fun V x => (A.S V x : Amb n)) (chart A.ρ) :=
    (A.smoothS.continuousOn.comp hc.continuousOn fun V hV => chart_ambient_coe _ hV).congr
      fun V _ => (normalizedExtension_coe (fun V x => (A.S V x : Amb n)) V).symm
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  exact continuous_pi fun x => ((continuous_apply x).comp h).subtype_mk _

private theorem unitKernel_nonneg (h : Observed A d) (hZ : ∀ r ∈ d.chart, 0 ≤ d.Z ∅ r)
    (V : Config g.Y n) (q : Config g.X n) : 0 ≤ unitKernel A V q := by
  rw [unitKernel_eq]
  refine indicator_nonneg (fun p hp => ?_) q
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (Finset.prod_nonneg fun x _ => ?_)
  · rw [h.partition]
    exact hZ (p, V) (by rw [h.chart_eq]; exact hp)
  · unfold Tests.ξ
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl

/-- Where the kernel does not vanish the residual is strictly inside the wall. -/
private theorem of_unitKernel_ne {V : Config g.Y n} {q : Config g.X n}
    (hk : unitKernel A V q ≠ 0) :
    q ∈ chart A.t.τ ∧ ∀ x, residualChord q (A.S V) x < 2 * A.t.σ := by
  rw [unitKernel_eq] at hk
  have hq := mem_of_indicator_ne_zero hk
  refine ⟨hq, fun x => ?_⟩
  rw [indicator_of_mem hq] at hk
  have hξ : A.t.ξ (residualChord q (A.S V) x) ≠ 0 := fun h0 => hk (by
    unfold Grid.regularIntegrand
    rw [Finset.prod_eq_zero (Finset.mem_univ x) h0, mul_zero])
  have hσ : 0 < A.t.σ := A.valid.2.2.2.2.2.2.2.2.2.2.1
  unfold Tests.ξ at hξ
  split at hξ
  · next hlt => exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith)
  · exact (hξ rfl).elim

private theorem chart_of_observed (h : Observed A d) {q : Config g.X n} {V : Config g.Y n}
    (hq : q ∈ chart A.t.τ) : (q, V) ∈ d.chart := by
  rw [h.chart_eq]
  exact hq

private theorem output_of_observed (h : Observed A d) {q : Config g.X n} {V : Config g.Y n}
    (hE : Ecut A.t.rate V < 8 * A.t.T)
    (hres : ∀ x, residualChord q (A.S V) x ≤ 2 * A.t.σ) : (q, V) ∈ d.output := by
  rw [h.output_eq]
  exact ⟨hE, hres⟩

private theorem regularFactor_eq (V : Config g.Y n) :
    g.regularFactor A.φ A.t A.b A.U A.S A.Z V =
      ∫ q, unitKernel A V q ∂productUnif g.X n := by
  simp_rw [unitKernel_eq]
  rw [integral_indicator (isOpen_chart A.t.τ).measurableSet]
  rfl

/-- The residual field is carried by admissible fields, and has the density of the kernel. -/
private theorem conditionalFine_eq (V : Config g.Y n) :
    g.conditionalFine A.φ A.t A.b A.U A.S A.Z V =
      ((productUnif g.X n).restrict (chart A.t.τ)).withDensity fun q =>
        ENNReal.ofReal (unitKernel A V q / g.regularFactor A.φ A.t A.b A.U A.S A.Z V) := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (isOpen_chart A.t.τ).measurableSet] with q hq
  rw [unitKernel_eq, indicator_of_mem hq]

private theorem isProbabilityMeasure_conditionalFine (h : Observed A d)
    (hZ : ∀ r ∈ d.chart, 0 ≤ d.Z ∅ r) {V : Config g.Y n} (hV : V ∈ chart A.ρ)
    (hI : 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V) :
    IsProbabilityMeasure (g.conditionalFine A.φ A.t A.b A.U A.S A.Z V) := by
  have := isProbabilityMeasure_sphUnif (n := n) (by have := h.admitted.three_le; omega)
  have : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  refine ⟨?_⟩
  have hi : Integrable (unitKernel A V) (productUnif g.X n) :=
    (continuous_unitKernel hV).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hzero : (chart A.t.τ).indicator (unitKernel A V) = unitKernel A V := by
    refine indicator_eq_self.2 fun q hq => (of_unitKernel_ne hq).1
  rw [conditionalFine_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.restrict.div_const _)
      (Eventually.of_forall fun q => div_nonneg (unitKernel_nonneg h hZ V q) hI.le),
    integral_div, ← integral_indicator (isOpen_chart A.t.τ).measurableSet, hzero,
    ← regularFactor_eq, div_self hI.ne', ENNReal.ofReal_one]

/-- The reverse measure of an observation, between the fields of the two levels. -/
@[expose] noncomputable def reverseFine (A : RegularData g n) (d : StepData g.X g.Y g.Y J n)
    (V : Config g.Y n) : Measure (Config g.X n) :=
  (g.reverseJoint A.φ A.t A.b A.U A.S (d.weights ∅) V).map
    fun z => (d.weights ∅).undo z.1 z.2

private theorem measurable_undo_pair (h : Observed A d) :
    Measurable fun z : State g.X g.Y n × d.Collection => (d.weights ∅).undo z.1 z.2 := by
  obtain ⟨C, P, c₀, cPath, hp, hs⟩ := h.admitted.rule
  exact (HistoryNormalisation.proof n h.admitted.three_le C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 g.coarse h.admitted.side g.X g.Y J d hp hs ∅
    MeasurableSet.empty).2.2.2.1

private theorem measurable_stepJoint (h : Observed A d) (V : Config g.Y n) :
    Measurable fun q : Config g.X n => (d.weights ∅).joint (q, V) := by
  obtain ⟨C, P, c₀, cPath, hp, hs⟩ := h.admitted.rule
  have hN := HistoryNormalisation.proof n h.admitted.three_le C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 g.coarse h.admitted.side g.X g.Y J d hp hs ∅
    MeasurableSet.empty
  have : IsFiniteMeasure (d.weights ∅).reference := hN.1
  exact (HistoryObservationKernel.measurable_joint (d.weights ∅)
    hN.2.2.1).comp measurable_prodMk_right

private theorem joint_apply (h : Observed A d) (q : Config g.X n) (V : Config g.Y n)
    {B : Set (Config g.X n)} (hB : MeasurableSet B) :
    (d.weights ∅).joint (q, V) ((fun z => (d.weights ∅).undo z.1 z.2) ⁻¹' B) =
      (d.weights ∅).reverse (q, V) B := by
  have hm : Measurable fun γ : d.Collection => (((q, V) : State g.X g.Y n), γ) :=
    measurable_const.prodMk measurable_id
  unfold HistoryWeights.joint HistoryWeights.reverse
  rw [Measure.map_apply hm (measurable_undo_pair h hB),
    Measure.map_apply (measurable_undo h.admitted (q, V)) hB]
  rfl

private theorem reverseFine_apply (h : Observed A d) (V : Config g.Y n)
    {B : Set (Config g.X n)} (hB : MeasurableSet B) :
    reverseFine A d V B = ∫⁻ q, (d.weights ∅).reverse (q, V) B
      ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V := by
  have hF := measurable_undo_pair h
  unfold reverseFine Grid.reverseJoint
  rw [show (d.weights ∅).Z = A.Z from h.partition.symm, Measure.map_apply hF hB,
    Measure.bind_apply (hF hB) (measurable_stepJoint h V).aemeasurable]
  exact lintegral_congr fun q => joint_apply h q V hB

theorem isProbabilityMeasure_reverseFine (h : Observed A d) (hZ : ∀ r ∈ d.chart, 0 ≤ d.Z ∅ r)
    {V : Config g.Y n} (hV : V ∈ chart A.ρ)
    (hI : 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V) :
    IsProbabilityMeasure (reverseFine A d V) := by
  have := isProbabilityMeasure_conditionalFine h hZ hV hI
  refine ⟨?_⟩
  rw [reverseFine_apply h V MeasurableSet.univ]
  have hae : ∀ᵐ q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V,
      (d.weights ∅).reverse (q, V) univ = 1 := by
    rw [conditionalFine_eq]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem (isOpen_chart A.t.τ).measurableSet] with q hq
    have := isProbabilityMeasure_reverse h.admitted (chart_of_observed h (V := V) hq)
    exact measure_univ
  rw [lintegral_congr_ae hae, lintegral_one, measure_univ]

/-- The reverse measure is carried by every closed set of fine fields which contains the fields
of positive input weight. -/
theorem reverseFine_compl_eq_zero (h : Observed A d) {V : Config g.Y n} (hV : V ∈ chart A.ρ)
    (hE : Ecut A.t.rate V < 8 * A.t.T) {S : Set (Config g.X n)} (hS : IsClosed S)
    (hin : ∀ z, 0 < d.inWeight z → z.1 ∈ S) : reverseFine A d V Sᶜ = 0 := by
  rw [reverseFine_apply h V hS.measurableSet.compl]
  have hae : ∀ᵐ q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V,
      (d.weights ∅).reverse (q, V) Sᶜ = 0 := by
    rw [conditionalFine_eq, ae_withDensity_iff
      (((continuous_unitKernel hV).measurable.div_const _).ennreal_ofReal)]
    refine Eventually.of_forall fun q hq => ?_
    have hk : unitKernel A V q ≠ 0 := fun h0 => hq (by rw [h0, zero_div, ENNReal.ofReal_zero])
    exact reverse_compl_eq_zero h.admitted
      (output_of_observed h hE fun x => ((of_unitKernel_ne hk).2 x).le) hS hin
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- The reverse expectation as a quotient of integrals of the kernel. -/
private theorem integral_reverseFine (h : Observed A d) (hZ : ∀ r ∈ d.chart, 0 ≤ d.Z ∅ r)
    {V : Config g.Y n} (hV : V ∈ chart A.ρ)
    (hI : 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V)
    (f : Config g.X n → ℝ) (hf : Continuous f) :
    ∫ q, f q ∂reverseFine A d V =
      (∫ q, unitKernel A V q * expectation d f (q, V) ∂productUnif g.X n) /
        g.regularFactor A.φ A.t A.b A.U A.S A.Z V := by
  have hF := measurable_undo_pair h
  have hprob := isProbabilityMeasure_reverseFine h hZ hV hI
  let κ : ProbabilityTheory.Kernel (Config g.X n) (State g.X g.Y n × d.Collection) :=
    ⟨fun q => (d.weights ∅).joint (q, V), measurable_stepJoint h V⟩
  set ν := g.conditionalFine A.φ A.t A.b A.U A.S A.Z V with hν
  have hL : g.reverseJoint A.φ A.t A.b A.U A.S (d.weights ∅) V = κ ∘ₘ ν := by
    unfold Grid.reverseJoint
    rw [show (d.weights ∅).Z = A.Z from h.partition.symm]
    rfl
  have hmap : reverseFine A d V = (κ ∘ₘ ν).map fun z => (d.weights ∅).undo z.1 z.2 := by
    unfold reverseFine
    rw [hL]
  have hfi : Integrable f (reverseFine A d V) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hmap] at hfi ⊢
  have hfF := (integrable_map_measure hf.measurable.aestronglyMeasurable hF.aemeasurable).1 hfi
  rw [integral_map hF.aemeasurable hf.measurable.aestronglyMeasurable,
    Measure.comp_eq_comp_const_apply,
    ProbabilityTheory.Kernel.integral_comp (by rwa [← Measure.comp_eq_comp_const_apply]),
    ProbabilityTheory.Kernel.const_apply]
  have hinner (q : Config g.X n) :
      ∫ z, f ((d.weights ∅).undo z.1 z.2) ∂κ q = expectation d f (q, V) := by
    have hm : Measurable fun γ : d.Collection => (((q, V) : State g.X g.Y n), γ) :=
      measurable_const.prodMk measurable_id
    exact integral_map hm.aemeasurable (hf.measurable.comp hF).aestronglyMeasurable
  simp_rw [Function.comp_def] at hfF ⊢
  simp_rw [hinner]
  rw [hν, conditionalFine_eq, integral_withDensity_eq_integral_toReal_smul
    (((continuous_unitKernel hV).measurable.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div,
    ← integral_indicator (isOpen_chart A.t.τ).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ chart A.t.τ
  · rw [indicator_of_mem hq, ENNReal.toReal_ofReal
      (div_nonneg (unitKernel_nonneg h hZ V q) hI.le), smul_eq_mul, div_mul_eq_mul_div]
  · have h0 : unitKernel A V q = 0 := by rw [unitKernel_eq, indicator_of_notMem hq]
    simp [indicator_of_notMem hq, h0]

/-- The integral of the kernel times the reverse expectation is continuous, P2:L4654. -/
private theorem continuousOn_numerator (h : Observed A d) {T : Set (Config g.Y n)}
    (hT : IsClosed T) (hTρ : T ⊆ chart A.ρ) (hTE : ∀ V ∈ T, Ecut A.t.rate V < 8 * A.t.T)
    (f : Config g.X n → ℝ) (hf : Continuous f) :
    ContinuousOn (fun V => ∫ q, unitKernel A V q * expectation d f (q, V)
      ∂productUnif g.X n) T := by
  have := isProbabilityMeasure_sphUnif (n := n) (by have := h.admitted.three_le; omega)
  have : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB (p : Config g.X n) (_ : p ∈ univ) : ‖f p‖ ≤ B :=
    (hB₀ p (mem_univ _)).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := (hT.isCompact.prod
    (isCompact_univ : IsCompact (univ : Set (Config g.X n)))).exists_bound_of_continuousOn
    (continuousOn_unitKernel.mono (prod_mono hTρ Subset.rfl))
  have hbound (V : Config g.Y n) (q : Config g.X n) :
      ‖unitKernel A V q * expectation d f (q, V)‖ ≤ ‖unitKernel A V q‖ * B := by
    rw [norm_mul]
    by_cases hq : q ∈ chart A.t.τ
    · exact mul_le_mul_of_nonneg_left (abs_expectation_le h.admitted f
        (fun p => hB p (mem_univ _)) (chart_of_observed h hq)) (norm_nonneg _)
    · rw [unitKernel_eq, indicator_of_notMem hq, norm_zero, zero_mul, zero_mul]
  intro V₀ hV₀
  refine continuousWithinAt_of_dominated (bound := fun _ => M * B) ?_ ?_ (integrable_const _)
    (Eventually.of_forall fun q => ?_)
  · filter_upwards [self_mem_nhdsWithin] with V hV
    exact ((continuous_unitKernel (hTρ hV)).measurable.mul
      ((measurable_expectation h.admitted f hf.measurable).comp
        measurable_prodMk_right)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with V hV
    refine Eventually.of_forall fun q => (hbound V q).trans ?_
    exact mul_le_mul_of_nonneg_right (hM (V, q) ⟨hV, mem_univ _⟩) hB0
  have hk : ContinuousWithinAt (fun V => unitKernel A V q) T V₀ :=
    (continuousOn_unitKernel.comp (continuous_id.prodMk continuous_const).continuousOn
      fun V hV => ⟨hTρ hV, mem_univ q⟩) V₀ hV₀
  by_cases h0 : unitKernel A V₀ q = 0
  · have hlim : Tendsto (fun V => ‖unitKernel A V q‖ * B) (𝓝[T] V₀) (𝓝 0) := by
      have := (hk.norm.mul_const B).tendsto
      rwa [h0, norm_zero, zero_mul] at this
    change Tendsto _ _ (𝓝 (unitKernel A V₀ q * expectation d f (q, V₀)))
    rw [h0, zero_mul]
    exact squeeze_zero_norm (fun V => hbound V q) hlim
  · obtain ⟨-, hres⟩ := of_unitKernel_ne h0
    have hnear : ∀ᶠ V in 𝓝[T] V₀, ∀ x, residualChord q (A.S V) x < 2 * A.t.σ := by
      refine eventually_all.2 fun x => ?_
      have hS : ContinuousWithinAt (fun V => (A.S V x : Amb n)) T V₀ :=
        continuous_subtype_val.continuousAt.comp_continuousWithinAt
          ((continuous_apply x).continuousAt.comp_continuousWithinAt
            ((continuousOn_centres.mono hTρ) V₀ hV₀))
      exact (continuousWithinAt_const.sub hS).norm.eventually_lt_const (hres x)
    set T' := T ∩ {V | ∀ x, residualChord q (A.S V) x < 2 * A.t.σ} with hT'
    have hmem : T' ∈ 𝓝[T] V₀ := inter_mem self_mem_nhdsWithin hnear
    have hmaps : MapsTo (fun V => ((q, V) : State g.X g.Y n)) T' d.output := fun V hV =>
      output_of_observed h (hTE V hV.1) fun x => (hV.2 x).le
    have he : ContinuousWithinAt (fun V => expectation d f (q, V)) T' V₀ :=
      (continuousOn_expectation h.admitted f hf _ (hmaps ⟨hV₀, hres⟩)).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt hmaps
    exact hk.mul (he.mono_of_mem_nhdsWithin hmem)

/-- The reverse expectations of continuous tests are continuous on a closed set of coarse fields
of the chart below the output threshold. -/
theorem continuousOn_integral_reverseFine (h : Observed A d) (hZ : ∀ r ∈ d.chart, 0 ≤ d.Z ∅ r)
    {T : Set (Config g.Y n)} (hT : IsClosed T) (hTρ : T ⊆ chart A.ρ)
    (hTE : ∀ V ∈ T, Ecut A.t.rate V < 8 * A.t.T)
    (hI : ∀ V ∈ T, 0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V)
    (f : Config g.X n → ℝ) (hf : Continuous f) :
    ContinuousOn (fun V => ∫ q, f q ∂reverseFine A d V) T := by
  have hone : Continuous fun _ : Config g.X n => (1 : ℝ) := continuous_const
  have hden : ContinuousOn (fun V => ∫ q, unitKernel A V q ∂productUnif g.X n) T := by
    refine (continuousOn_numerator h hT hTρ hTE _ hone).congr fun V _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ chart A.t.τ
    · have := isProbabilityMeasure_reverse h.admitted (chart_of_observed h (V := V) hq)
      change unitKernel A V q = unitKernel A V q * expectation d (fun _ => 1) (q, V)
      rw [← integral_reverse h.admitted _ hone, integral_const, probReal_univ, one_smul, mul_one]
    · change unitKernel A V q = unitKernel A V q * expectation d (fun _ => 1) (q, V)
      rw [unitKernel_eq, indicator_of_notMem hq, zero_mul]
  refine ((continuousOn_numerator h hT hTρ hTE f hf).div (hden.congr fun V _ => ?_)
    fun V hV => (hI V hV).ne').congr fun V hV => ?_
  · exact regularFactor_eq V
  · exact integral_reverseFine h hZ (hTρ hV) (hI V hV) f hf

end SigmaModel.CalReverseSupport
