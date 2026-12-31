module

public import SigmaModel.Statements.Del.ReverseBias
public import SigmaModel.Proofs.Del.ReverseResidualBias.HistoryGradient
public import SigmaModel.Proofs.Grad.ProjectionVariance.Observation

/-!
# Integrating the weighted block estimate

P2:L3837–3846. At a fixed observation the compact residual support gives
fixed-volume integrable bounds for the restored test derivatives and the
deletion form. The resulting constant in the gradient estimate comes from
the block bound and a period-independent exponential sum.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open SigmaModel.GradProjectionVariance

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]
  (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)

private theorem compact_restored_bounds (V : Config g.Y 3)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    {Q : Set (Config g.X 3)} (hQ : IsCompact Q) (hQc : Q ⊆ chart D.tests.τ)
    {f : Config g.X 3 → ℂ}
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Q, FieldBounds p f M (q,V) := by
  have hsub : Prod.fst '' p.chart ⊆ chart D.tests.τ := by
    rintro _ ⟨r, hr, rfl⟩
    rwa [hchart] at hr
  have ha : IsCompact ((fun q : Config g.X 3 => (q,V)) '' Q) :=
    hQ.image (continuous_id.prodMk continuous_const)
  have hac : (fun q : Config g.X 3 => (q,V)) '' Q ⊆ p.chart := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hchart]
    exact hQc hq
  obtain ⟨M, hM, hF⟩ := exists_bounds p hp hs ((continuousOn_of_smooth hfs).mono hsub)
    (fun x => (continuousOn_siteSq hfs x).mono hsub) ha hac
  exact ⟨M, hM, fun q hq => hF (q,V) ⟨q,hq,rfl⟩⟩

/-- Integrability of the fine gradient terms under a compactly supported reverse draw. -/
theorem integrable_restored_gradients (V : Config g.Y 3)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    [IsFiniteMeasure (compactResidual D V)]
    {Q : Set (Config g.X 3)} (hQ : IsCompact Q) (hQc : Q ⊆ chart D.tests.τ)
    (hμ : ∀ᵐ q ∂compactResidual D V, q ∈ Q)
    {f : Config g.X 3 → ℂ}
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ))) :
    (∀ q ∈ Q, ∀ x, Integrable (fun γ => complexSiteSq f (Collection.undo γ (q,V)).1 x)
      (p.π ∅ (q,V))) ∧
    ∀ x, Integrable (fun q => ∫ γ, complexSiteSq f (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V))
      (compactResidual D V) := by
  obtain ⟨N, -, hN⟩ := compact_restored_bounds D p V hp hs hchart hQ hQc hfs
  obtain ⟨H, hHfin, hH⟩ := exists_lawKernel p le_rfl hR hp hs
  let := hHfin
  let K := H.comap (fun q : Config g.X 3 => (q,V)) measurable_prodMk_right
  have hK (q : Config g.X 3) : K q = p.π ∅ (q,V) := hH (q,V)
  have hm (x : g.X) : Measurable (fun z : Config g.X 3 × p.Collection =>
      complexSiteSq f (Collection.undo z.2 (z.1,V)).1 x) :=
    (measurable_siteSq f x).comp ((HistorySiteOmission.measurable_collection_undo hp.normalized).fst
      |>.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have hprob (q : Config g.X 3) (hq : q ∈ Q) :
      IsProbabilityMeasure (p.π ∅ (q,V)) ∧ ∀ᵐ γ ∂p.π ∅ (q,V), p.active ∅ (q,V) γ := by
    apply law_facts p le_rfl hR hp hs
    rw [hchart]
    exact hQc hq
  have hbound (q : Config g.X 3) (hq : q ∈ Q) (x : g.X) :
      ∀ᵐ γ ∂p.π ∅ (q,V), ‖complexSiteSq f (Collection.undo γ (q,V)).1 x‖ ≤ N := by
    filter_upwards [(hprob q hq).2] with γ hγ
    rw [Real.norm_of_nonneg (siteSq_nonneg _ _ _)]
    exact (hN q hq γ hγ).2.2 x
  refine ⟨fun q hq x => ?_, fun x => ?_⟩
  · have := (hprob q hq).1
    exact Integrable.of_bound ((hm x).comp measurable_prodMk_left).aestronglyMeasurable N
      (hbound q hq x)
  · simp_rw [← hK]
    refine Integrable.of_bound
      ((hm x).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable N ?_
    filter_upwards [hμ] with q hq
    simp only [hK]
    have := (hprob q hq).1
    exact (norm_integral_le_of_norm_le_const (hbound q hq x)).trans_eq (by simp)

private theorem integrable_history_removal (V : Config g.Y 3)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) [IsFiniteMeasure (compactResidual D V)]
    (hQ : ∀ᵐ q ∂compactResidual D V, (q,V) ∈ p.chart)
    {f : Config g.X 3 → ℂ} (hf : Measurable f) (hbf : boundedTest f) {u : ℝ}
    (hu : 0 ≤ u) (o : g.Y) :
    Integrable (fun q => historyRemoval p u (some o) f (q,V)) (compactResidual D V) := by
  obtain ⟨H, hHfin, hH⟩ := exists_lawKernel p le_rfl hR hp hs
  let := hHfin
  let K := H.comap (fun q : Config g.X 3 => (q,V)) measurable_prodMk_right
  have hK (q : Config g.X 3) : K q = p.π ∅ (q,V) := hH (q,V)
  obtain ⟨M, hM₀, hM⟩ := hbf
  have hm : Measurable (fun z : Config g.X 3 × p.Collection =>
      removalTerm p u (some o) f ((z.1,V), z.2)) :=
    (measurable_removalTerm p hp.normalized hf u (some o)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  simp_rw [historyRemoval_eq, ← hK]
  refine Integrable.of_bound
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
    (∑ _ : g.TestLabel, (M + M) ^ 2) ?_
  filter_upwards [hQ] with q hq
  simp only [hK]
  have := (law_facts p le_rfl hR hp hs hq).1
  have hterm : ∀ᵐ γ ∂p.π ∅ (q,V),
      ‖removalTerm p u (some o) f ((q,V),γ)‖ ≤ ∑ _ : g.TestLabel, (M + M) ^ 2 := by
    refine .of_forall fun γ => ?_
    rw [Real.norm_of_nonneg (removalTerm_nonneg p hu (some o) f _)]
    exact removalTerm_le p hu (some o) (hM _) (fun _ => hM _)
  simpa using norm_integral_le_of_norm_le_const hterm

/-- The history block estimate integrated in the residual law and compared with
the weighted cost of P2:L3733. -/
theorem integrated_history_gradient_le (V : Config g.Y 3)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    (hblock : p.block = g.index) [IsFiniteMeasure (compactResidual D V)]
    {Q : Set (Config g.X 3)} (hQ : IsCompact Q) (hQc : Q ⊆ chart D.tests.τ)
    (hμ : ∀ᵐ q ∂compactResidual D V, q ∈ Q)
    {f : Config g.X 3 → ℂ} (hf : Measurable f) (hbf : boundedTest f)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean p f ∘ splitState))
      (ambientChart (splitState ⁻¹' p.chart)))
    {B u u₀ cDel e N : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hu : 0 ≤ u) (hu₀ : u ≤ u₀) (hee : e ≤ Real.exp (-cDel * D.b)) (o : g.Y)
    (hSum : ∑ y, Real.exp (-(u₀ - u) * siteDist o y) ≤ N)
    (hblockSq : ∀ q ∈ Q, ∀ y, gradBlockSq p (historyMean p f) (q,V) y ≤
      B * (∫ γ, ∑ x, if p.block x = y then
        complexSiteSq f (Collection.undo γ (q,V)).1 x else 0 ∂p.π ∅ (q,V)) +
      B * e * historyRemoval p u₀ (some y) f (q,V)) :
    ∑ x, Real.exp (-u₀ * siteDist o (g.index x)) *
        (∫ q, complexSiteSq (fun q => historyMean p f (q,V)) q x ∂compactResidual D V) ≤
      B * (1 + N) * DelReverseCost D p u cDel f o V := by
  let μ := compactResidual D V
  let G (q : Config g.X 3) := historyMean p f (q,V)
  let w (t : ℝ) (x : g.X) := Real.exp (-t * siteDist o (g.index x))
  let A (q : Config g.X 3) (x : g.X) :=
    ∫ γ, complexSiteSq f (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V)
  let S (t : ℝ) (q : Config g.X 3) :=
    ∫ γ, ∑ x, w t x * complexSiteSq f (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V)
  let R (q : Config g.X 3) := historyRemoval p u (some o) f (q,V)
  have hQchart (q : Config g.X 3) (hq : q ∈ Q) : (q,V) ∈ p.chart := by
    rw [hchart]
    exact hQc hq
  obtain ⟨hAi, hAo⟩ := integrable_restored_gradients D p V hp hs hR hchart hQ hQc hμ hfs
  have hRi : Integrable R μ :=
    integrable_history_removal D p V hp hs hR (hμ.mono hQchart) hf hbf hu o
  have hS_eq (t : ℝ) (q : Config g.X 3) (hq : q ∈ Q) :
      S t q = ∑ x, w t x * A q x := by
    unfold S A
    rw [integral_finsetSum _ (fun x _ => (hAi q hq x).const_mul _)]
    simp only [integral_const_mul]
  have hSi (t : ℝ) : Integrable (S t) μ :=
    (integrable_finsetSum _ fun x _ => (hAo x).const_mul _).congr
      (hμ.mono fun q hq => (hS_eq t q hq).symm)
  have hGsr : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart D.tests.τ)) :=
    GradProjectionVariance.contDiffOn_restrict
      (H := historyMean p f ∘ splitState) V hGs (fun q hq => by rw [hchart]; exact hq)
  have hi (x : g.X) : Integrable (fun q => complexSiteSq G q x) μ := by
    have hc := (continuousOn_siteSq hGsr x).mono hQc
    obtain ⟨K, hK⟩ := hQ.exists_bound_of_continuousOn hc
    exact Integrable.of_bound (measurable_siteSq G x).aestronglyMeasurable K (hμ.mono hK)
  have hpoint : ∀ᵐ q ∂μ, ∑ x, w u₀ x * complexSiteSq G q x ≤
      B * S u q + B * e * N * R q := by
    obtain ⟨M, -, hM⟩ := hbf
    filter_upwards [hμ] with q hq
    have hr := hQchart q hq
    have := (law_facts p le_rfl hR hp hs hr).1
    have hfine := weighted_fine_gradient p hr hp.domains.1 hp.normalized hGs hu hu₀
      (mul_nonneg hB he) o hSum hf hM (hAi q hq) (hblockSq q hq)
    simp only [hblock] at hfine
    refine hfine.trans (add_le_add ?_ le_rfl)
    change B * S u₀ q ≤ B * S u q
    apply mul_le_mul_of_nonneg_left _ hB
    rw [hS_eq u₀ q hq, hS_eq u q hq]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun γ => siteSq_nonneg _ _ _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu₀) (Nat.cast_nonneg _))
  have h_int := integral_mono_ae (integrable_finsetSum _ fun x _ => (hi x).const_mul _)
    (((hSi u).const_mul B).add (hRi.const_mul (B * e * N))) hpoint
  simp only [Pi.add_apply] at h_int
  rw [integral_finsetSum _ (fun x _ => (hi x).const_mul _),
    integral_add ((hSi u).const_mul B) (hRi.const_mul (B * e * N))] at h_int
  simp only [integral_const_mul] at h_int
  refine h_int.trans ?_
  have hgrad : 0 ≤ ∫ q, S u q ∂μ := integral_nonneg fun q =>
    integral_nonneg fun γ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.exp_nonneg _) (siteSq_nonneg _ _ _)
  have hrem : 0 ≤ ∫ q, R q ∂μ :=
    integral_nonneg fun q => historyRemoval_nonneg p hu _ _ _
  unfold DelReverseCost residualRemoval
  change B * (∫ q, S u q ∂μ) + B * e * N * (∫ q, R q ∂μ) ≤
    B * (1 + N) * ((∫ q, S u q ∂μ) + Real.exp (-cDel * D.b) * (∫ q, R q ∂μ))
  have hpos : 0 ≤ B * N * (∫ q, S u q ∂μ) +
      B * Real.exp (-cDel * D.b) * (∫ q, R q ∂μ) := by positivity
  have heu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hee hN) hrem) hB
  linarith

end SigmaModel.DelReverseResidualBias
