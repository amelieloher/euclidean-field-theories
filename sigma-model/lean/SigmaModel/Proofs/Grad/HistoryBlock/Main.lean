module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.HistoryBlock.Extension
public import SigmaModel.Proofs.Grad.HistoryBlock.Smooth
public import SigmaModel.Proofs.Grad.HistoryBlock.Velocity
public import SigmaModel.Proofs.Grad.HistoryBlock.Derivative
public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.Moments.Proof
public import SigmaModel.Proofs.Hist.BirthScore.Proof
public import SigmaModel.Proofs.Hist.ScoreCovariance.Covariance
public import SigmaModel.Proofs.Hist.ScoreCovariance.Identity
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# `GradHistoryBlock` (P2:L3529–3551, L3659–3663)

The common derivative of the history average and the local error estimate. The test is replaced
near a chart state by a function which is smooth everywhere and agrees with it near every
reconstructed spin. For this function `HistoryScoreIdentity` gives the derivative of the average,
`HistoryScoreCovariance` bounds the score term at one block, and the velocity bound follows from
`HistoryMoments` and the block structure of the inverse moves.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
  SigmaModel.Stiff
open scoped Topology ComplexConjugate

namespace SigmaModel.GradHistoryBlock

open HistoryPartitionSmooth

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- What is used of the history law at the states of the chart. -/
private structure Facts (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) : Prop where
  rules : RuleProperties d C P c₀ cPath
  smooth : RuleSmooth d C P
  undo : ∀ s : State X Y n, Measurable fun γ : d.Collection => (Collection.undo γ s).1
  prob : ∀ s ∈ d.chart, IsProbabilityMeasure (d.π ∅ s)
  active : ∀ s ∈ d.chart, ∀ᵐ γ ∂d.π ∅ s, d.active ∅ s γ

private theorem facts (hn : 3 ≤ n) (hR : 3 ≤ R) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) : Facts d C P c₀ cPath := by
  obtain ⟨-, -, -, hu, -, hint⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 R hR X Y J d hp hs ∅ MeasurableSet.empty
  exact ⟨hp, hs, fun s => hu.comp (measurable_const.prodMk measurable_id),
    fun s hs => (hint s hs).2.2.1, fun s hs => (hint s hs).2.2.2⟩

/-- Near a chart state the test agrees, around every reconstructed spin, with one function which
is smooth everywhere. -/
private theorem exists_local (hn : 3 ≤ n) (hR : 3 ≤ R) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {f : Config X n → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (Prod.fst '' d.chart)))
    {s : State X Y n} (hsc : s ∈ d.chart) :
    ∃ (O : Set (State X Y n)) (F : (X → Amb n) → ℂ), IsOpen O ∧ s ∈ O ∧ O ⊆ d.chart ∧
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ t ∈ O, ∀ γ : d.Collection, d.active ∅ t γ →
        F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ t).1)] normalizedExtension f := by
  obtain ⟨-, hinv, -⟩ := HistoryInverseSupport.proof n hn C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 R hR X Y J d hp hs
  obtain ⟨K, hK, hmem, hKc⟩ := exists_compact_subset hp.domains.1 hsc
  obtain ⟨K', hK', hK'c, hundo⟩ := hinv K hK hKc
  have hU : IsOpen (Prod.fst '' d.chart) := isOpenMap_fst _ hp.domains.1
  have hcont : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hsub : Bg.ambientConfig '' (Prod.fst '' K') ⊆ ambientChart (Prod.fst '' d.chart) := by
    rintro _ ⟨q, hq, rfl⟩
    exact CompactLocalCentres.ambientChart_coe _ q (image_mono hK'c hq)
  obtain ⟨F, hF, hFe⟩ := exists_contDiff_eventuallyEq
    (CompactLocalCentres.isOpen_ambientChart _ hU) hf ((hK'.image continuous_fst).image hcont)
    hsub
  refine ⟨interior K, F, isOpen_interior, hmem, interior_subset.trans hKc, hF,
    fun t ht γ ha => hFe _ ⟨_, ⟨_, ?_, rfl⟩, rfl⟩⟩
  exact hundo t (interior_subset ht) γ ha.2.1 fun g hg => subset_closure (ha.2.2 g hg).2

omit [Fintype X] [DecidableEq X] in
private theorem value_eq {F : (X → Amb n) → ℂ} {f : Config X n → ℂ} {q : Config X n}
    (h : F =ᶠ[𝓝 (Bg.ambientConfig q)] normalizedExtension f) : F (Bg.ambientConfig q) = f q :=
  h.self_of_nhds.trans (CompactLocalCentres.normalizedExtension_coe f q)

omit [Fintype X] [DecidableEq X] in
private theorem exists_bound {F : (X → Amb n) → ℂ} (hF : Continuous F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : Config X n, ‖F (Bg.ambientConfig q)‖ ≤ M := by
  have hcont : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hF.comp hcont).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun q => (hM q trivial).trans (le_max_left _ _)⟩

/-- The history test of `f` agrees almost surely with that of the smooth function. -/
private theorem test_ae (A : Facts d C P c₀ cPath) {f : Config X n → ℂ}
    {F : (X → Amb n) → ℂ} {t : State X Y n} (ht : t ∈ d.chart)
    (h : ∀ γ : d.Collection, d.active ∅ t γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ t).1)] normalizedExtension f) :
    historyTest d f t =ᵐ[d.π ∅ t] fun γ => F (Bg.ambientConfig (Collection.undo γ t).1) := by
  filter_upwards [A.active t ht] with γ hγ
  exact (value_eq (h γ hγ)).symm

private theorem memLp_test (A : Facts d C P c₀ cPath) {f : Config X n → ℂ} (hf : Measurable f)
    {F : (X → Amb n) → ℂ} (hF : Continuous F) {t : State X Y n} (ht : t ∈ d.chart)
    (h : ∀ γ : d.Collection, d.active ∅ t γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ t).1)] normalizedExtension f) :
    MemLp (historyTest d f t) 2 (d.π ∅ t) := by
  have := A.prob t ht
  obtain ⟨M, -, hM⟩ := exists_bound hF
  refine MemLp.of_bound (hf.comp (A.undo t)).aestronglyMeasurable M ?_
  filter_upwards [test_ae d A ht h] with γ hγ
  rw [hγ]
  exact hM _

/-- Smoothness of the history average near a state where the smooth function is available. -/
private theorem contDiffAt_mean (hn : 3 ≤ n) (hR : 3 ≤ R) (A : Facts d C P c₀ cPath)
    {f : Config X n → ℂ} {O : Set (State X Y n)} (hO : IsOpen O) (hOc : O ⊆ d.chart)
    {F : (X → Amb n) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (h : ∀ t ∈ O, ∀ γ : d.Collection, d.active ∅ t γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ t).1)] normalizedExtension f)
    {v₀ : X ⊕ Y → Amb n} (hv₀ : v₀ ∈ ambientChart (splitState ⁻¹' O)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (lift (historyMean d f)) v₀ := by
  set Fre : (X → Amb n) → ℝ := Complex.reCLM ∘ F with hFre
  set Fim : (X → Amb n) → ℝ := Complex.imCLM ∘ F with hFim
  have hre : ContDiff ℝ (⊤ : ℕ∞) Fre := Complex.reCLM.contDiff.comp hF
  have him : ContDiff ℝ (⊤ : ℕ∞) Fim := Complex.imCLM.contDiff.comp hF
  have hv₀c : v₀ ∈ ambientChart (splitState ⁻¹' d.chart) := by
    obtain ⟨hvn, hr⟩ := (mem_ambientChart_iff _ _).mp hv₀
    exact (mem_ambientChart_iff _ _).mpr ⟨hvn, hOc hr⟩
  have hcd {G : (X → Amb n) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
      ContDiffAt ℝ (⊤ : ℕ∞)
        (lift (fun r => ∫ γ, G (Bg.ambientConfig (Collection.undo γ r).1) ∂d.π ∅ r)) v₀ :=
    (contDiffOn_average d hn hR A.rules A.smooth hG).contDiffAt
      ((isOpen_chartSet A.rules.domains.1).mem_nhds hv₀c)
  have hsum := (Complex.ofRealCLM.contDiff.contDiffAt.comp v₀ (hcd hre)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp v₀ (hcd him)).mul
      (contDiffAt_const (c := Complex.I)))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chartSet hO).mem_nhds hv₀] with v hv
  obtain ⟨hvn, hr⟩ := (mem_ambientChart_iff _ _).mp hv
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, lift_of_mem _ hvn]
  set t := stateOf v hvn with ht
  have := A.prob t (hOc hr)
  have hint : Integrable (fun γ => F (Bg.ambientConfig (Collection.undo γ t).1))
      (d.π ∅ t) := by
    obtain ⟨M, -, hM⟩ := exists_bound hF.continuous
    have hcont : Continuous fun q : Config X n => F (Bg.ambientConfig q) :=
      hF.continuous.comp
        (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
    exact Integrable.of_bound (hcont.measurable.comp (A.undo t)).aestronglyMeasurable M
      (.of_forall fun γ => hM _)
  have hmean : historyMean d f t =
      ∫ γ, F (Bg.ambientConfig (Collection.undo γ t).1) ∂d.π ∅ t :=
    integral_congr_ae (test_ae d A (hOc hr) (h t hr))
  have h1 := Complex.reCLM.integral_comp_comm hint
  have h2 := Complex.imCLM.integral_comp_comm hint
  rw [hmean]
  conv_lhs => rw [← Complex.re_add_im
    (∫ γ, F (Bg.ambientConfig (Collection.undo γ t).1) ∂d.π ∅ t)]
  simp only [hFre, hFim, Function.comp_apply]
  rw [h1, h2]
  rfl

/-- The derivative of the history average of a smooth test in ambient coordinates. -/
private noncomputable def testDeriv (F : (X → Amb n) → ℂ) (r : State X Y n)
    (γ : d.Collection) (w : X ⊕ Y → Amb n) : ℂ :=
  fderiv ℝ (lift (fun s => F (Bg.ambientConfig (Collection.undo γ s).1))) (amb r) w

private theorem testDeriv_eq (A : Facts d C P c₀ cPath) {F : (X → Amb n) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (r : State X Y n) (γ : d.Collection)
    (w : X ⊕ Y → Amb n) :
    testDeriv d F r γ w =
      fderiv ℝ F (Bg.ambientConfig (Collection.undo γ r).1) (gradUndoVelocity d r γ w) := by
  set Φ := CompactLocalCentres.readSites (n := n) (Sum.inl : X → X ⊕ Y) with hΦ
  have hread (s : State X Y n) : Φ (amb s) = Bg.ambientConfig s.1 := by
    funext x
    rw [hΦ, CompactLocalCentres.readSites_apply]
    rfl
  have he : lift (fun s => F (Bg.ambientConfig (Collection.undo γ s).1)) =ᶠ[𝓝 (amb r)]
      F ∘ Φ ∘ transport (Collection.undo γ) := by
    filter_upwards [isOpen_nonzero.mem_nhds (amb_mem_nonzero r)] with v hv
    rw [lift_of_mem _ hv, Function.comp_apply, Function.comp_apply, transport_of_mem _ hv, hread]
  have hd : DifferentiableAt ℝ (transport (Collection.undo γ)) (amb r) := by
    obtain ⟨B, hB⟩ := uniformJets_undo d A.smooth 1
    exact (hB γ (amb r) ⟨r, rfl⟩).smooth.differentiableAt (by simp)
  have hpt : Φ (transport (Collection.undo γ) (amb r)) =
      Bg.ambientConfig (Collection.undo γ r).1 := by
    rw [transport_amb, hread]
  have hFd : DifferentiableAt ℝ F (Φ (transport (Collection.undo γ) (amb r))) :=
    (hF.differentiable (by simp)) _
  have h1 : HasFDerivAt (F ∘ Φ ∘ transport (Collection.undo γ))
      ((fderiv ℝ F (Φ (transport (Collection.undo γ) (amb r)))).comp
        (Φ.comp (fderiv ℝ (transport (Collection.undo γ)) (amb r)))) (amb r) :=
    hFd.hasFDerivAt.comp (amb r) (Φ.hasFDerivAt.comp (amb r) hd.hasFDerivAt)
  have h2 : gradUndoVelocity d r γ w = Φ (fderiv ℝ (transport (Collection.undo γ)) (amb r) w) := by
    funext x
    rw [gradUndoVelocity_eq d A.smooth, hΦ, CompactLocalCentres.readSites_apply]
  unfold testDeriv
  rw [he.fderiv_eq, h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hpt, h2]

private theorem integrable_testDeriv (A : Facts d C P c₀ cPath) {F : (X → Amb n) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (r : State X Y n) [IsFiniteMeasure (d.π ∅ r)]
    (w : X ⊕ Y → Amb n) : Integrable (fun γ => testDeriv d F r γ w) (d.π ∅ r) := by
  have hcont : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  obtain ⟨B, hB⟩ := uniformJets_test d A.smooth hF 1
  have hm : Measurable fun γ => testDeriv d F r γ w := by
    have h1 : Continuous fun z : Config X n × (X → Amb n) =>
        fderiv ℝ F (Bg.ambientConfig z.1) z.2 :=
      ((hF.continuous_fderiv (by simp)).comp (hcont.comp continuous_fst)).clm_apply
        continuous_snd
    have h2 : Measurable fun γ : d.Collection => gradUndoVelocity d r γ w :=
      measurable_pi_iff.mpr fun x => measurable_gradUndoVelocity d A.smooth A.undo r w x
    have h3 : Measurable fun γ : d.Collection =>
        fderiv ℝ F (Bg.ambientConfig (Collection.undo γ r).1) (gradUndoVelocity d r γ w) :=
      h1.measurable.comp ((A.undo r).prodMk h2)
    rwa [show (fun γ => testDeriv d F r γ w) = fun γ : d.Collection =>
      fderiv ℝ F (Bg.ambientConfig (Collection.undo γ r).1) (gradUndoVelocity d r γ w) from
      funext fun γ => testDeriv_eq d A hF r γ w]
  refine Integrable.of_bound hm.aestronglyMeasurable (B * ‖w‖) (.of_forall fun γ => ?_)
  refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
  rw [← norm_iteratedFDeriv_one]
  exact (hB γ (amb r) ⟨r, rfl⟩).norm_le 1 le_rfl

omit [NeZero R] in
private theorem score_smul (E : Set d.Word) (r : State X Y n) (z : X ⊕ Y) (t : ℝ) (v : Amb n)
    (γ : d.Collection) : d.score E r z (t • v) γ = t * d.score E r z v γ := by
  have h (w : Amb n) (f : State X Y n → ℝ) :
      jointJet f r ![z] ![w] = fderiv ℝ (lift f) (amb r) (Pi.single z w) := by
    unfold jointJet jet
    rw [iteratedFDeriv_one_apply]
    simp only [Matrix.cons_val_fin_one]
    rfl
  unfold StepData.score
  split_ifs
  · rw [h, h, Pi.single_smul, map_smul, smul_eq_mul]
  · rw [mul_zero]

private theorem histCov_smul {S : Type} [MeasurableSpace S] (μ : Measure S) (t : ℝ)
    (F G : S → ℂ) : histCov μ (fun s => (t : ℂ) * F s) G = (t : ℂ) * histCov μ F G := by
  unfold histCov
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [integral_const_mul]
  rw [← mul_sub, map_mul, Complex.conj_ofReal, mul_assoc]

private theorem histCov_sum {S ι : Type*} {m : MeasurableSpace S} {μ : Measure S}
    [IsFiniteMeasure μ] (T : Finset ι) {F : ι → S → ℂ} {G : S → ℂ}
    (hF : ∀ i ∈ T, Integrable (F i) μ) (hG : AEStronglyMeasurable G μ) {M : ℝ}
    (hM : ∀ s, ‖G s‖ ≤ M) :
    ∫ s, conj (∑ i ∈ T, F i s - ∫ y, ∑ i ∈ T, F i y ∂μ) * (G s - ∫ y, G y ∂μ) ∂μ =
      ∑ i ∈ T, ∫ s, conj (F i s - ∫ y, F i y ∂μ) * (G s - ∫ y, G y ∂μ) ∂μ := by
  have hint (i : ι) (hi : i ∈ T) : Integrable
      (fun s => conj (F i s - ∫ y, F i y ∂μ) * (G s - ∫ y, G y ∂μ)) μ := by
    have h1 : Integrable (fun s => conj (F i s - ∫ y, F i y ∂μ)) μ :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp ((hF i hi).sub (integrable_const _))
    refine h1.mul_bdd (c := M + ‖∫ y, G y ∂μ‖) (hG.sub aestronglyMeasurable_const)
      (.of_forall fun s => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hM s) le_rfl)
  rw [← integral_finsetSum T hint]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [integral_finsetSum T hF]
  rw [← Finset.sum_sub_distrib, map_sum, Finset.sum_mul]

/-- The real score at one site as a complex function of the collection. -/
private noncomputable def cScore (r : State X Y n) (z : X ⊕ Y) (v : Amb n)
    (γ : d.Collection) : ℂ :=
  (d.score ∅ r z v γ : ℂ)

omit [NeZero R] in
private theorem cScore_smul (r : State X Y n) (z : X ⊕ Y) (t : ℝ) (v : Amb n) :
    cScore d r z (t • v) = fun γ => (t : ℂ) * cScore d r z v γ := by
  funext γ
  rw [cScore, cScore, score_smul, Complex.ofReal_mul]

omit [DecidableEq X] [DecidableEq Y] in
private theorem exists_unit (w : Amb n) : ∃ v : Amb n, ‖v‖ ≤ 1 ∧ w = ‖w‖ • v := by
  by_cases h : w = 0
  · exact ⟨0, by simp, by simp [h]⟩
  · exact ⟨‖w‖⁻¹ • w, (norm_smul_inv_norm (𝕜 := ℝ) h).le,
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w).symm⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem stateOf_amb (r : State X Y n) : stateOf (amb r) (amb_mem_nonzero r) = r := by
  have h (w : X ⊕ Y) : unitSpin (amb r w) (amb_mem_nonzero r w) = joinState r w := by
    apply Subtype.ext
    change hat (joinState r w : Amb n) = _
    rw [hat, norm_eq_of_mem_sphere, inv_one, one_smul]
  exact congrArg splitState (funext h)

/-- The derivative of the history average: the direct term and the covariance with the sum of
the scores. -/
private theorem fderiv_mean (hn : 3 ≤ n) (hR : 3 ≤ R) (A : Facts d C P c₀ cPath)
    {f : Config X n → ℂ} {O : Set (State X Y n)} (hO : IsOpen O) (hOc : O ⊆ d.chart)
    {F : (X → Amb n) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (h : ∀ t ∈ O, ∀ γ : d.Collection, d.active ∅ t γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ t).1)] normalizedExtension f)
    {r : State X Y n} (hrO : r ∈ O)
    (hsc : ∀ z (v : Amb n), ‖v‖ ≤ 1 → Integrable (cScore d r z v) (d.π ∅ r))
    (u : X ⊕ Y → Amb n) :
    fderiv ℝ (lift (historyMean d f)) (amb r) u =
      (∫ γ, testDeriv d F r γ u ∂d.π ∅ r) +
        histCov (d.π ∅ r) (fun γ => ∑ z, cScore d r z (u z) γ)
          (fun γ => F (Bg.ambientConfig (Collection.undo γ r).1)) := by
  have hr : r ∈ d.chart := hOc hrO
  have := A.prob r hr
  set D := fderiv ℝ (lift (historyMean d f)) (amb r) with hD
  set Φ := fun γ : d.Collection => F (Bg.ambientConfig (Collection.undo γ r).1) with hΦ
  have hcont : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hFc : Continuous fun q : Config X n => F (Bg.ambientConfig q) := hF.continuous.comp hcont
  obtain ⟨M, -, hM⟩ := exists_bound hF.continuous
  have hΦm : Measurable Φ := hFc.measurable.comp (A.undo r)
  -- the score identity for the smooth test
  have hid (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
      D (Pi.single z v) = (∫ γ, testDeriv d F r γ (Pi.single z v) ∂d.π ∅ r) +
        histCov (d.π ∅ r) (cScore d r z v) Φ := by
    set G : State X Y n × d.Collection → ℂ :=
      fun p => F (Bg.ambientConfig (Collection.undo p.2 p.1).1) with hG
    have hGm : Measurable G := by
      have hC : 1 ≤ C := A.rules.positive.1
      obtain ⟨-, -, -, hu, -, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC
        A.rules.positive.2.2.1 A.rules.positive.2.2.2 R hR X Y J d A.rules A.smooth ∅
        MeasurableSet.empty
      exact hFc.measurable.comp hu
    have hjets := uniformJets_test d A.smooth hF
    have hsm : ∀ γ : d.Collection, ContDiffOn ℝ 1
        (normalizedExtension (fun s => G (splitState s, γ)))
        (ambientChart (splitState ⁻¹' d.chart)) := by
      intro γ v' hv'
      obtain ⟨hvn, -⟩ := (mem_ambientChart_iff _ _).mp hv'
      obtain ⟨B, hB⟩ := hjets 1
      have h1 := (hB γ _ ⟨stateOf v' hvn, rfl⟩).smooth
      rw [← radial_eq_amb hvn] at h1
      have h2 := h1.comp v' (HistoryPartitionSmooth.contDiffAt_radial (r := 1) hvn)
      refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isOpen_nonzero.mem_nhds hvn] with w hw
      change lift (fun s => F (Bg.ambientConfig (Collection.undo γ s).1)) w =
        lift (fun s => F (Bg.ambientConfig (Collection.undo γ s).1)) (radial w)
      exact (lift_radial _ hw).symm
    have hbd : ∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K, ∀ γ z v, ‖v‖ ≤ 1 →
          ‖G (s, γ)‖ + ‖complexJet (fun s' => G (s', γ)) s ![z] ![v]‖ ≤ M := by
      intro K _ _
      obtain ⟨B, hB⟩ := hjets 1
      refine ⟨max M 0 + max B 0, add_nonneg (le_max_right _ _) (le_max_right _ _),
        fun s _ γ z' v' hv' => add_le_add ((hM _).trans (le_max_left _ _)) ?_⟩
      unfold complexJet jet
      rw [iteratedFDeriv_one_apply]
      simp only [Matrix.cons_val_fin_one]
      refine (ContinuousLinearMap.le_of_opNorm_le _ (c := max B 0) ?_ _).trans ?_
      · rw [← norm_iteratedFDeriv_one]
        exact ((hB γ (amb s) ⟨s, rfl⟩).norm_le 1 le_rfl).trans (le_max_left _ _)
      · refine mul_le_of_le_one_right (le_max_right _ _) ?_
        rw [Pi.norm_single]
        exact hv'
    have key := HistoryScoreIdentity.proof n hn C P c₀ cPath A.rules.positive.1
      A.rules.positive.2.2.1 A.rules.positive.2.2.2 R hR X Y J d A.rules A.smooth ∅
      MeasurableSet.empty G hGm hsm hbd r hr z v hv
    have hjet (g : State X Y n → ℂ) :
        complexJet g r ![z] ![v] = fderiv ℝ (lift g) (amb r) (Pi.single z v) := by
      unfold complexJet jet
      rw [iteratedFDeriv_one_apply]
      simp only [Matrix.cons_val_fin_one]
      rfl
    have hnear : lift (fun s => ∫ γ, G (s, γ) ∂d.π ∅ s) =ᶠ[𝓝 (amb r)]
        lift (historyMean d f) := by
      have hmem : amb r ∈ ambientChart (splitState ⁻¹' O) :=
        (mem_ambientChart_iff _ _).mpr ⟨amb_mem_nonzero r, (stateOf_amb r).symm ▸ hrO⟩
      filter_upwards [(isOpen_chartSet hO).mem_nhds hmem] with w hw
      obtain ⟨hwn, ht⟩ := (mem_ambientChart_iff _ _).mp hw
      rw [lift_of_mem _ hwn, lift_of_mem _ hwn]
      exact (integral_congr_ae (test_ae d A (hOc ht) (h _ ht))).symm
    rw [hjet, hnear.fderiv_eq] at key
    simp only [hjet] at key
    exact key
  -- every ambient direction at one site, by linearity
  have hsite (z : X ⊕ Y) (w : Amb n) :
      D (Pi.single z w) = (∫ γ, testDeriv d F r γ (Pi.single z w) ∂d.π ∅ r) +
        histCov (d.π ∅ r) (cScore d r z w) Φ := by
    obtain ⟨v, hv, hw⟩ := exists_unit w
    set t := ‖w‖ with ht
    have h1 : (fun γ => testDeriv d F r γ (Pi.single z (t • v))) =
        fun γ => (t : ℂ) * testDeriv d F r γ (Pi.single z v) := by
      funext γ
      rw [testDeriv, testDeriv, Pi.single_smul, map_smul, Complex.real_smul]
    rw [hw, cScore_smul, histCov_smul, h1, integral_const_mul, Pi.single_smul, map_smul,
      hid z v hv, Complex.real_smul, mul_add]
  have hsc' (z : X ⊕ Y) (w : Amb n) : Integrable (cScore d r z w) (d.π ∅ r) := by
    obtain ⟨v, hv, hw⟩ := exists_unit w
    rw [hw, cScore_smul]
    exact (hsc z v hv).const_mul _
  have hu : u = ∑ z, Pi.single z (u z) := (Finset.univ_sum_single u).symm
  have h1 : D u = ∑ z, D (Pi.single z (u z)) := by
    conv_lhs => rw [hu]
    rw [map_sum]
  have h2 : (∫ γ, testDeriv d F r γ u ∂d.π ∅ r) =
      ∑ z, ∫ γ, testDeriv d F r γ (Pi.single z (u z)) ∂d.π ∅ r := by
    rw [← integral_finsetSum _ fun z _ => integrable_testDeriv d A hF r _]
    refine integral_congr_ae (.of_forall fun γ => ?_)
    simp only [testDeriv]
    conv_lhs => rw [hu]
    rw [map_sum]
  rw [h1, h2, Finset.sum_congr rfl fun z _ => hsite z (u z), Finset.sum_add_distrib]
  congr 1
  exact (histCov_sum Finset.univ (fun z _ => hsc' z (u z)) hΦm.aestronglyMeasurable
    fun γ => hM _).symm

/-- The removal form of the test is that of the smooth function. -/
private theorem removal_eq (A : Facts d C P c₀ cPath) {f : Config X n → ℂ}
    {F : (X → Amb n) → ℂ} {r : State X Y n} (hr : r ∈ d.chart)
    (h : ∀ γ : d.Collection, d.active ∅ r γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ r).1)] normalizedExtension f)
    (u₀ : ℝ) (o : Site R R) :
    historyRemoval d u₀ (some o) f r = d.form ∅ r (spatialWeight d o u₀)
      (fun γ => F (Bg.ambientConfig (Collection.undo γ r).1)) := by
  unfold historyRemoval StepData.form
  refine integral_congr_ae ?_
  filter_upwards [A.active r hr] with γ hγ
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : historyTest d f r γ = F (Bg.ambientConfig (Collection.undo γ r).1) :=
    (value_eq (h γ hγ)).symm
  have h2 : historyTest d f r (Collection.erase γ j) =
      F (Bg.ambientConfig (Collection.undo (Collection.erase γ j) r).1) :=
    (value_eq (h _ (HistoryInverseExists.active_erase hγ j))).symm
  rw [h1, h2]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem form_nonneg (E : Set d.Word) (r : State X Y n) (o : Site R R) (u₀ : ℝ)
    (G : d.Collection → ℂ) : 0 ≤ d.form E r (spatialWeight d o u₀) G := by
  refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
  dsimp only
  split
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The score term for a velocity supported on one block. -/
private theorem score_bound (A : Facts d C P c₀ cPath) {r : State X Y n} (o : Site R R)
    [IsProbabilityMeasure (d.π ∅ r)] {Φ : d.Collection → ℂ} (hΦm : Measurable Φ) {M : ℝ}
    (hM : ∀ γ, ‖Φ γ‖ ≤ M) {K D : ℝ}
    (hsc : ∀ z (v : Amb n), ‖v‖ ≤ 1 → Integrable (cScore d r z v) (d.π ∅ r))
    (hcov : ∀ z (v : Amb n), ‖v‖ ≤ 1 → d.blockOf z = o →
      ‖histCov (d.π ∅ r) (cScore d r z v) Φ‖ ^ 2 ≤ K * D)
    (hK : 0 ≤ K * D) (u : X ⊕ Y → Amb n) (hu : ∀ z, d.blockOf z ≠ o → u z = 0) :
    ‖histCov (d.π ∅ r) (fun γ => ∑ z, cScore d r z (u z) γ) Φ‖ ^ 2 ≤
      countSq u * (C * (K * D)) := by
  set B := Finset.univ.filter (fun z => d.blockOf z = o) with hB
  have hsc' (z : X ⊕ Y) (w : Amb n) : Integrable (cScore d r z w) (d.π ∅ r) := by
    obtain ⟨v, hv, hw⟩ := exists_unit w
    rw [hw, cScore_smul]
    exact (hsc z v hv).const_mul _
  have h1 : histCov (d.π ∅ r) (fun γ => ∑ z, cScore d r z (u z) γ) Φ =
      ∑ z ∈ B, histCov (d.π ∅ r) (cScore d r z (u z)) Φ := by
    have h2 : (fun γ => ∑ z, cScore d r z (u z) γ) =
        fun γ => ∑ z ∈ B, cScore d r z (u z) γ := by
      funext γ
      refine (Finset.sum_subset (Finset.subset_univ B) fun z _ hz => ?_).symm
      have h0 : u z = 0 := hu z fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h3 := congrFun (cScore_smul d r z 0 (0 : Amb n)) γ
      rw [h0]
      simpa using h3
    rw [h2]
    exact histCov_sum B (fun z _ => hsc' z (u z)) hΦm.aestronglyMeasurable hM
  have h2 (z : X ⊕ Y) (hz : z ∈ B) :
      ‖histCov (d.π ∅ r) (cScore d r z (u z)) Φ‖ ≤ ‖u z‖ * Real.sqrt (K * D) := by
    obtain ⟨v, hv, hw⟩ := exists_unit (u z)
    set t := ‖u z‖ with ht
    rw [hw, cScore_smul, histCov_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ht ▸ norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (ht ▸ norm_nonneg _)
    exact Real.le_sqrt_of_sq_le (hcov z v hv (Finset.mem_filter.mp hz).2)
  have h3 : ‖histCov (d.π ∅ r) (fun γ => ∑ z, cScore d r z (u z) γ) Φ‖ ≤
      ∑ z ∈ B, ‖u z‖ * Real.sqrt (K * D) := by
    rw [h1]
    exact norm_sum_le_of_le _ h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt hK, ← mul_assoc (countSq u)]
  refine mul_le_mul_of_nonneg_right ?_ hK
  refine (sq_sum_le_card_mul_sum_sq (s := B) (f := fun z => ‖u z‖)).trans ?_
  rw [mul_comm (countSq u)]
  refine mul_le_mul (A.rules.blockSize o) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (zero_le_one.trans A.rules.positive.1)
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- The direct term for a tangent velocity supported on one block. -/
private theorem direct_bound (A : Facts d C P c₀ cPath) {f : Config X n → ℂ}
    {F : (X → Amb n) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {r : State X Y n} (hr : r ∈ d.chart)
    (h : ∀ γ : d.Collection, d.active ∅ r γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ r).1)] normalizedExtension f)
    (o : Site R R) (u : X ⊕ Y → Amb n) (htan : Tangent (joinState r) u)
    (hu : ∀ z, d.blockOf z ≠ o → u z = 0) (hcount : countSq u ≤ 1) {Bv : ℝ}
    (hvi : Integrable (fun γ => ∑ x : X, if d.block x = o then
      ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0) (d.π ∅ r))
    (hvb : (∫ γ, ∑ x : X, if d.block x = o then
      ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0 ∂d.π ∅ r) ≤ Bv) :
    ‖∫ γ, testDeriv d F r γ u ∂d.π ∅ r‖ ^ 2 ≤ (2 * Bv + 2) *
      ∫ γ, (∑ x, if d.block x = o then complexSiteSq f (Collection.undo γ r).1 x else 0)
        ∂d.π ∅ r := by
  have := A.prob r hr
  set S := Finset.univ.filter (fun x => d.block x = o) with hS
  set v := fun γ : d.Collection => gradUndoVelocity d r γ u with hv
  set V := fun γ => ∑ x ∈ S, ‖v γ x‖ ^ 2 with hV
  set σ := fun q : Config X n => ∑ x ∈ S, ∑ j,
    ‖fderiv ℝ F (Bg.ambientConfig q) (spinDir q x j)‖ ^ 2 with hσ
  set W := fun γ : d.Collection => σ (Collection.undo γ r).1 with hW
  have hcont : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hdir (x : X) (j : Fin n) : Continuous fun q : Config X n => spinDir q x j := by
    have h1 : Continuous fun q : Config X n => (q x : Amb n) :=
      continuous_subtype_val.comp (continuous_apply x)
    refine continuous_pi fun y => ?_
    by_cases hy : y = x
    · subst hy
      simp only [spinDir, Pi.single_eq_same, Bg.spinProj]
      fun_prop
    · simp only [spinDir, Pi.single_eq_of_ne hy]
      exact continuous_const
  have hσc : Continuous σ :=
    continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ =>
      ((((hF.continuous_fderiv (by simp)).comp hcont).clm_apply (hdir x j)).norm).pow 2
  have hσ0 (q : Config X n) : 0 ≤ σ q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 (γ : d.Collection) : 0 ≤ V γ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0 (γ : d.Collection) : 0 ≤ W γ := hσ0 _
  have hWm : Measurable W := hσc.measurable.comp (A.undo r)
  have hVm : Measurable V := Finset.measurable_sum _ fun x _ =>
    (measurable_gradUndoVelocity d A.smooth A.undo r u x).norm.pow_const 2
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hσc.continuousOn
  have hWi : Integrable W (d.π ∅ r) :=
    Integrable.of_bound hWm.aestronglyMeasurable M (.of_forall fun γ => hM _ trivial)
  have hsum (g : X → ℝ) : (∑ x : X, if d.block x = o then g x else 0) = ∑ x ∈ S, g x := by
    rw [hS, Finset.sum_filter]
  simp only [hsum] at hvi hvb ⊢
  have hu1 : ∑ x ∈ S, ‖u (.inl x)‖ ^ 2 ≤ 1 := by
    refine le_trans ?_ hcount
    rw [countSq, Fintype.sum_sum_type]
    exact le_add_of_le_of_nonneg (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hVle (γ : d.Collection) :
      V γ ≤ 2 * (∑ x ∈ S, ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2) + 2 := by
    have h1 (x : X) : ‖v γ x‖ ^ 2 ≤
        2 * ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 + 2 * ‖u (.inl x)‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_norm_sub_add (v γ x) (u (.inl x))) 2
      refine h2.trans ?_
      nlinarith [sq_nonneg (‖v γ x - u (.inl x)‖ - ‖u (.inl x)‖)]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hVb : Integrable (fun γ => 2 * (∑ x ∈ S,
      ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2) + 2) (d.π ∅ r) :=
    (hvi.const_mul 2).add (integrable_const 2)
  have hVi : Integrable V (d.π ∅ r) := by
    refine hVb.mono' hVm.aestronglyMeasurable (.of_forall fun γ => ?_)
    rw [Real.norm_of_nonneg (hV0 γ)]
    exact hVle γ
  have hVint : (∫ γ, V γ ∂d.π ∅ r) ≤ 2 * Bv + 2 := by
    refine (integral_mono hVi hVb hVle).trans ?_
    rw [integral_add (hvi.const_mul 2) (integrable_const 2), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    linarith
  -- the pointwise bound at active collections
  have hpt : ∀ᵐ γ ∂d.π ∅ r, ‖testDeriv d F r γ u‖ ≤ Real.sqrt (V γ) * Real.sqrt (W γ) ∧
      W γ = ∑ x ∈ S, complexSiteSq f (Collection.undo γ r).1 x := by
    filter_upwards [A.active r hr] with γ hγ
    have htv : Tangent (Collection.undo γ r).1 (v γ) := by
      intro x
      have hd := differentiableAt_back d A.smooth
        ((memberList γ).flatMap fun g => g.attempts.reverse) r
      have he : Collection.undo γ =
          back d ((memberList γ).flatMap fun g => g.attempts.reverse) :=
        funext fun s => undo_eq_back d (memberList γ) s
      rw [← he] at hd
      have h1 := tangent_fderiv_transport hd u (.inl x)
      rw [← gradUndoVelocity_eq d A.smooth] at h1
      exact h1
    have hzero (x : X) (hx : x ∉ S) : v γ x = 0 := by
      have hxo : d.block x ≠ o := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨N, hb, -, -⟩ := undo_block_bound d A.rules A.smooth (d.block x) hγ.2.1 r u htan
      have h0 : blockNorm d (d.block x) u = 0 :=
        Finset.sum_eq_zero fun z hz => by
          rw [hu z (by rw [(Finset.mem_filter.mp hz).2]; exact hxo), norm_zero]
      rw [h0, mul_zero] at hb
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp
        (le_antisymm hb (blockNorm_nonneg d _ _)) (.inl x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      rw [hv]
      dsimp only
      rw [gradUndoVelocity_eq d A.smooth]
      exact norm_eq_zero.mp h1
    constructor
    · have h1 := norm_sq_apply_le (fderiv ℝ F (Bg.ambientConfig (Collection.undo γ r).1))
        (Collection.undo γ r).1 S (v γ) htv hzero
      rw [testDeriv_eq d A hF, ← Real.sqrt_mul (hV0 γ)]
      exact Real.le_sqrt_of_sq_le h1
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hd : DifferentiableAt ℝ (normalizedExtension f)
          (Bg.ambientConfig (Collection.undo γ r).1) :=
        ((hF.differentiable (by simp)) _).congr_of_eventuallyEq (h γ hγ).symm
      rw [complexSiteSq_eq f _ _ hd, ← (h γ hγ).fderiv_eq]
  have hWf : (∫ γ, W γ ∂d.π ∅ r) =
      ∫ γ, ∑ x ∈ S, complexSiteSq f (Collection.undo γ r).1 x ∂d.π ∅ r :=
    integral_congr_ae (hpt.mono fun γ h => h.2)
  rw [← hWf]
  have hmem (g : d.Collection → ℝ) (hg0 : ∀ γ, 0 ≤ g γ) (hgi : Integrable g (d.π ∅ r)) :
      MemLp (fun γ => Real.sqrt (g γ)) (ENNReal.ofReal 2) (d.π ∅ r) := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hgi.aestronglyMeasurable)).mpr ?_
    exact hgi.congr (.of_forall fun γ => (Real.sq_sqrt (hg0 γ)).symm)
  have hV2 := hmem V hV0 hVi
  have hW2 := hmem W hW0 hWi
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := d.π ∅ r) Real.HolderConjugate.two_two
    (.of_forall fun γ => Real.sqrt_nonneg (V γ)) (.of_forall fun γ => Real.sqrt_nonneg (W γ))
    hV2 hW2
  have hsq (g : d.Collection → ℝ) (hg0 : ∀ γ, 0 ≤ g γ) :
      (∫ γ, Real.sqrt (g γ) ^ (2 : ℝ) ∂d.π ∅ r) = ∫ γ, g γ ∂d.π ∅ r :=
    integral_congr_ae (.of_forall fun γ => by
      dsimp only
      rw [Real.rpow_two, Real.sq_sqrt (hg0 γ)])
  rw [hsq V hV0, hsq W hW0, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  have hprod : Integrable (fun γ => Real.sqrt (V γ) * Real.sqrt (W γ)) (d.π ∅ r) := by
    rw [ENNReal.ofReal_ofNat] at hV2 hW2
    exact hV2.integrable_mul hW2
  have hnorm : ‖∫ γ, testDeriv d F r γ u ∂d.π ∅ r‖ ≤
      Real.sqrt (∫ γ, V γ ∂d.π ∅ r) * Real.sqrt (∫ γ, W γ ∂d.π ∅ r) :=
    (norm_integral_le_of_norm_le hprod (hpt.mono fun γ h => h.1)).trans hholder
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  have hVn : 0 ≤ ∫ γ, V γ ∂d.π ∅ r := integral_nonneg hV0
  have hWn : 0 ≤ ∫ γ, W γ ∂d.π ∅ r := integral_nonneg hW0
  rw [mul_pow, Real.sq_sqrt hVn, Real.sq_sqrt hWn]
  exact mul_le_mul_of_nonneg_right hVint hWn

/-- The gradient of the history average at one block, P2:L3548–3551: the direct term, the score
term and the velocity bound at the coordinate directions of the block. -/
private theorem block_gradient_bound (A : Facts d C P c₀ cPath) {f : Config X n → ℂ}
    {F : (X → Amb n) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {r : State X Y n} (hr : r ∈ d.chart)
    (hFr : ∀ γ : d.Collection, d.active ∅ r γ →
      F =ᶠ[𝓝 (Bg.ambientConfig (Collection.undo γ r).1)] normalizedExtension f)
    (o : Site R R) {Bv Bs e D : ℝ} (hBv : 0 ≤ Bv) (hBs : 0 ≤ Bs) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hD : 0 ≤ D) (G : State X Y n → ℂ)
    (hGd : DifferentiableAt ℝ (normalizedExtension (G ∘ splitState))
      (Bg.ambientConfig (joinState r)))
    (S : (X ⊕ Y → Amb n) → ℂ)
    (hderiv : ∀ u, fderiv ℝ (lift G) (amb r) u =
      (∫ γ, testDeriv d F r γ u ∂d.π ∅ r) + S u)
    (hS : ∀ u, (∀ z, d.blockOf z ≠ o → u z = 0) → ‖S u‖ ^ 2 ≤ C * Bs * e * countSq u * D)
    (hvel : ∀ u, Tangent (joinState r) u →
      Integrable (fun γ => ∑ x : X, if d.block x = o then
        ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0) (d.π ∅ r) ∧
      (∫ γ, ∑ x : X, if d.block x = o then
        ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0 ∂d.π ∅ r) ≤
        Bv * e * ∑ z : X ⊕ Y, if d.blockOf z = o then ‖u z‖ ^ 2 else 0) :
    gradBlockSq d G r o ≤
      n * C * (4 * (Bv + 1)) *
          (∫ γ, (∑ x, if d.block x = o then complexSiteSq f (Collection.undo γ r).1 x else 0)
            ∂d.π ∅ r) +
        n * C * (2 * (C * Bs)) * (e * D) := by
  set I := ∫ γ, (∑ x, if d.block x = o then
    complexSiteSq f (Collection.undo γ r).1 x else 0) ∂d.π ∅ r with hI
  have hC0 : 0 ≤ C := zero_le_one.trans A.rules.positive.1
  have hI0 : 0 ≤ I := by
    refine integral_nonneg fun γ => Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · unfold complexSiteSq siteDerivativeSq
      positivity
    · exact le_rfl
  have hdir (z : X ⊕ Y) (hz : d.blockOf z = o) (j : Fin n) :
      ‖fderiv ℝ (lift G) (amb r) (spinDir (joinState r) z j)‖ ^ 2 ≤
        4 * (Bv + 1) * I + 2 * (C * Bs) * (e * D) := by
    set u := spinDir (joinState r) z j with hu
    have htan : Tangent (joinState r) u := tangent_spinDir _ _ _
    have hcount : countSq u ≤ 1 := countSq_spinDir_le _ _ _
    have hsupp : ∀ z', d.blockOf z' ≠ o → u z' = 0 := by
      intro z' hz'
      have hne : z' ≠ z := fun hh => hz' (hh ▸ hz)
      rw [hu, spinDir, Pi.single_eq_of_ne hne]
    obtain ⟨hvi, hvb⟩ := hvel u htan
    have hQ : (∑ z' : X ⊕ Y, if d.blockOf z' = o then ‖u z'‖ ^ 2 else 0) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun z' _ => ?_) hcount
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have hvb' : (∫ γ, ∑ x : X, if d.block x = o then
        ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0 ∂d.π ∅ r) ≤ Bv := by
      refine hvb.trans ?_
      refine (mul_le_mul (mul_le_of_le_one_right hBv he1) hQ
        (Finset.sum_nonneg fun z' _ => ?_) hBv).trans_eq (mul_one _)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have h1 := direct_bound d A hF hr hFr o u htan hsupp hcount hvi hvb'
    have h2 : ‖S u‖ ^ 2 ≤ C * Bs * (e * D) := by
      refine (hS u hsupp).trans ?_
      rw [← mul_assoc (C * Bs)]
      refine mul_le_mul_of_nonneg_right ?_ hD
      exact (mul_le_mul_of_nonneg_left hcount
        (mul_nonneg (mul_nonneg hC0 hBs) he0)).trans_eq (mul_one _)
    rw [hderiv u]
    have h3 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (∫ γ, testDeriv d F r γ u ∂d.π ∅ r) (S u)) 2
    refine h3.trans ?_
    have h4 := add_sq_le (a := ‖∫ γ, testDeriv d F r γ u ∂d.π ∅ r‖) (b := ‖S u‖)
    linarith
  set T := 4 * (Bv + 1) * I + 2 * (C * Bs) * (e * D) with hT
  have hT0 : 0 ≤ T := by positivity
  have hsite (z : X ⊕ Y) (hz : d.blockOf z = o) :
      complexSiteSq (G ∘ splitState) (joinState r) z ≤ n * T := by
    rw [complexSiteSq_eq _ _ _ hGd]
    refine (Finset.sum_le_card_nsmul _ _ T fun j _ => hdir z hz j).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hblock : gradBlockSq d G r o ≤ C * (n * T) := by
    unfold gradBlockSq
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_card_nsmul _ _ (n * T) fun z hz =>
      hsite z (Finset.mem_filter.mp hz).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (A.rules.blockSize o) (mul_nonneg (Nat.cast_nonneg _) hT0)
  refine hblock.trans_eq ?_
  rw [hT]
  ring

end SigmaModel.GradHistoryBlock

namespace SigmaModel

open GradHistoryBlock HistoryPartitionSmooth

/-- t.grad.project/gradient, Step 1: the common history derivative and the local error estimate,
P2:L3529–3551 and L3659–3663. -/
theorem GradHistoryBlock.proof : GradHistoryBlock.Stmt := by
  intro n hn C α c₀ cPath u₀ hC hα hc₀ hcP hu₀ hu₀α P sStar
  obtain ⟨Bm, cm, bm, hBm, hcm, hbm, hmom⟩ :=
    HistoryMoments.proof_of HistoryWordSum.proof HistoryBirthRates.proof n hn α hα C P c₀ cPath
      sStar hC hc₀ hcP (momentOrder C) (one_le_momentOrder C)
  obtain ⟨Bs, cs, bs, hBs, hcs, hbs, hcov⟩ :=
    HistoryScoreCovariance.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨Bf, cf, bf, -, -, -, hfis⟩ :=
    HistoryBirthScore.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set Bv := 4 * C * Bm with hBv
  have hBv0 : 0 ≤ Bv := by positivity
  set B1 := n * C * (4 * (Bv + 1)) with hB1
  set B2 := n * C * (2 * (C * Bs)) with hB2
  have hB10 : 0 ≤ B1 := by positivity
  have hB20 : 0 ≤ B2 := by positivity
  have hCBs : 0 ≤ C * Bs := by positivity
  set B := Bv + C * Bs + B1 + B2 + 1 with hB
  set c := min cm cs with hc
  have hc0 : 0 < c := lt_min hcm hcs
  refine ⟨B, c, max bm (max bs bf), by positivity, hc0, hbm.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ h hb hp hs hin f hfm hf r hr G Ft
  have hbmm : bm ≤ h.b := (le_max_left _ _).trans hb
  have hbss : bs ≤ h.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbff : bf ≤ h.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hbpos : 0 ≤ h.b := zero_le_one.trans hp.positive.2.1
  set e := Real.exp (-c * h.b) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0.le) hbpos)
  have hexp {c' : ℝ} (hc' : c ≤ c') : Real.exp (-c' * h.b) ≤ e :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc') hbpos)
  have A := facts h hn hR hp hs
  have := A.prob r hr
  obtain ⟨O, F, hO, hrO, hOc, hF, hFe⟩ := exists_local h hn hR hp hs hf hr
  have hFr := hFe r hrO
  set Φ := fun γ : h.Collection => F (Bg.ambientConfig (Collection.undo γ r).1) with hΦ
  have hΦm : Measurable Φ := (hF.continuous.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply x))).measurable.comp (A.undo r)
  obtain ⟨M, hM0, hM⟩ := exists_bound hF.continuous
  have hsc (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
      Integrable (cScore h r z v) (h.π ∅ r) := by
    obtain ⟨hm, hi, -, -⟩ := hfis R hR X Y J h hbff hp hs hin ∅ MeasurableSet.empty r hr z v hv
      0 le_rfl (by positivity)
    exact (((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
      one_le_two).ofReal
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (lift (historyMean h f))
      (ambientChart (splitState ⁻¹' h.chart)) := by
    intro v hv
    obtain ⟨hvn, hs'⟩ := (mem_ambientChart_iff _ _).mp hv
    obtain ⟨O', F', hO', hsO, hOc', hF', hFe'⟩ := exists_local h hn hR hp hs hf hs'
    exact (contDiffAt_mean h hn hR A hO' hOc' hF' hFe'
      ((mem_ambientChart_iff _ _).mpr ⟨hvn, hsO⟩)).contDiffWithinAt
  have hpoint : Bg.ambientConfig (joinState r) = amb r := rfl
  have hvel (u : X ⊕ Y → Amb n) (hu : Tangent (joinState r) u) (o : Site R R) :
      Integrable (fun γ => ∑ x : X, if h.block x = o then
        ‖gradUndoVelocity h r γ u x - u (.inl x)‖ ^ 2 else 0) (h.π ∅ r) ∧
      (∫ γ, ∑ x : X, if h.block x = o then
        ‖gradUndoVelocity h r γ u x - u (.inl x)‖ ^ 2 else 0 ∂h.π ∅ r) ≤
        Bv * e * ∑ z : X ⊕ Y, if h.blockOf z = o then ‖u z‖ ^ 2 else 0 := by
    obtain ⟨h1, h2⟩ := velocity_bound h hp hs A.undo r (A.active r hr) u hu o
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun z _ => ?_))⟩
    · rw [hBv, mul_assoc (4 * C)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hmom R hR X Y J h hbmm hp hs hin ∅ MeasurableSet.empty r hr o).trans
        (mul_le_mul_of_nonneg_left (hexp (min_le_left _ _)) hBm.le)
    · split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  set Dr := fun o : Site R R => historyRemoval h u₀ (some o) f r with hDr
  have hDform (o : Site R R) : Dr o = h.form ∅ r (spatialWeight h o u₀) Φ :=
    removal_eq h A hr hFr u₀ o
  have hD0 (o : Site R R) : 0 ≤ Dr o := hDform o ▸ form_nonneg h _ _ _ _ _
  have hscore (u : X ⊕ Y → Amb n) (o : Site R R) (hu : ∀ z, h.blockOf z ≠ o → u z = 0) :
      ‖histCov (h.π ∅ r) (fun γ => ∑ z, cScore h r z (u z) γ) Φ‖ ^ 2 ≤
        C * Bs * e * countSq u * Dr o := by
    have h1 := score_bound h A o (r := r) hΦm (fun γ => hM _) (K := Bs * e) (D := Dr o) hsc
      (fun z v hv hz => by
        have h2 := hcov R hR X Y J h hbss hp hs hin ∅ MeasurableSet.empty r hr z v hv u₀ hu₀.le
          hu₀α Φ hΦm ⟨M, hM0, fun γ => hM _⟩
        rw [hz, ← hDform] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hexp (min_le_right _ _)) hBs.le) (hD0 o)))
      (mul_nonneg (mul_nonneg hBs.le he0.le) (hD0 o)) u hu
    exact h1.trans_eq (by ring)
  have hderiv (u : X ⊕ Y → Amb n) :=
    fderiv_mean h hn hR A hO hOc hF hFe hrO hsc u
  have hcovF (u : X ⊕ Y → Amb n) :
      histCov (h.π ∅ r) (fun γ => ((∑ z, h.score ∅ r z (u z) γ : ℝ) : ℂ)) Ft =
        histCov (h.π ∅ r) (fun γ => ∑ z, cScore h r z (u z) γ) Φ := by
    have h1 : (fun γ => ((∑ z, h.score ∅ r z (u z) γ : ℝ) : ℂ)) =
        fun γ => ∑ z, cScore h r z (u z) γ := by
      funext γ
      rw [Complex.ofReal_sum]
      rfl
    have h2 : Ft =ᵐ[h.π ∅ r] Φ := test_ae h A hr hFr
    rw [h1]
    unfold histCov
    rw [integral_congr_ae h2]
    exact integral_congr_ae (h2.mono fun γ hγ => by simp only [hγ])
  refine ⟨memLp_test h A hfm hF.continuous hr hFr, hsmooth, ?_, ?_, ?_⟩
  · intro u hu o
    obtain ⟨h1, h2⟩ := hvel u hu o
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) he0.le) (Finset.sum_nonneg fun z _ => ?_))⟩
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · intro u hu
    dsimp only
    rw [hcovF]
    refine ⟨?_, fun o ho => ?_⟩
    · rw [hpoint]
      refine (hderiv u).trans ?_
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [A.active r hr] with γ hγ
      rw [testDeriv_eq h A hF, (hFr γ hγ).fderiv_eq]
    · refine (hscore u o ho).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he0.le)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hD0 o))
  · intro o
    set I := ∫ γ, (∑ x, if h.block x = o then
      complexSiteSq f (Collection.undo γ r).1 x else 0) ∂h.π ∅ r with hI
    have hI0 : 0 ≤ I := by
      refine integral_nonneg fun γ => Finset.sum_nonneg fun x _ => ?_
      split_ifs
      · unfold complexSiteSq siteDerivativeSq
        positivity
      · exact le_rfl
    have hGd : DifferentiableAt ℝ (normalizedExtension (G ∘ splitState))
        (Bg.ambientConfig (joinState r)) :=
      (hsmooth.contDiffAt ((isOpen_chartSet hp.domains.1).mem_nhds
        ((mem_ambientChart_iff _ _).mpr ⟨amb_mem_nonzero r,
          (stateOf_amb r).symm ▸ hr⟩))).differentiableAt (by simp)
    have hblock := block_gradient_bound h A hF hr hFr o hBv0 hBs.le he0.le he1 (hD0 o) G hGd
      (fun u => histCov (h.π ∅ r) (fun γ => ∑ z, cScore h r z (u z) γ) Φ) hderiv
      (fun u hu => hscore u o hu) (fun u hu => hvel u hu o)
    have h1 : B1 ≤ B := by linarith
    have h2 : B2 ≤ B := by linarith
    change gradBlockSq h G r o ≤ B * I + B * e * Dr o
    rw [mul_assoc B e]
    exact hblock.trans (add_le_add (mul_le_mul_of_nonneg_right h1 hI0)
      (mul_le_mul_of_nonneg_right h2 (mul_nonneg he0.le (hD0 o))))

end SigmaModel

end
