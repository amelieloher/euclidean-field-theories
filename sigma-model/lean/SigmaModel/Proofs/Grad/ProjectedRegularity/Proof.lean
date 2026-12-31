module

public import SigmaModel.Proofs.Grad.ProjectedRegularity.Formula
public import SigmaModel.Proofs.Grad.MetricDual.Proof
public import SigmaModel.Proofs.Compact.Laws.LawGuards
public import SigmaModel.Proofs.Hist.InverseEnergy.Measure

/-!
# `GradProjectedRegularity` (P2:L3499–3503, L3553)

`GradProjectedRegularity.Stmt` asks that the projected average `F`, cut to the chart, be
measurable: the hypotheses read the centres only near the small chart, so nothing is asked of `F`
outside it. `GradProjectedRegularity.proof` proves the statement. Proved here, under exactly its
hypotheses:

* `F` cut to the chart is measurable;
* `F` is measurable if the centres are;
* `F` is smooth on the chart, and both integrability claims hold as stated.

`GradProjectedRegularity.of_measurable_centres` gives in addition the measurability of `F` itself
under the single extra hypothesis `Measurable D.centres`.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.GradProjectedRegularity

/-! ### Continuity of the gradients of a test which is smooth on the chart -/

section Cost

variable {R n : ℕ} [NeZero R] {τ : ℝ}

omit [NeZero R] in
private theorem continuous_ambient :
    Continuous (Bg.ambientConfig : Config (Site R R) n → Site R R → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem continuousOn_derivative {f : Config (Site R R) n → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ))) :
    ContinuousOn (fun q => derivative f q) (chart τ) := by
  have ho : IsOpen (ambientChart (chart (R := R) (n := n) τ)) :=
    CompactLocalCentres.isOpen_ambientChart _ (CompactLaws.isOpen_chart τ)
  exact (hf.continuousOn_fderiv_of_isOpen ho (by norm_num)).comp continuous_ambient.continuousOn
    fun q hq => CompactLocalCentres.ambientChart_coe _ q hq

private theorem continuousOn_siteDerivativeSq {f : Config (Site R R) n → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ)))
    (x : Site R R) :
    ContinuousOn (fun q => siteDerivativeSq f q x) (chart τ) := by
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.pow ?_ 2
  refine (continuousOn_derivative hf).clm_apply (Continuous.continuousOn ?_)
  have hq : Continuous fun q : Config (Site R R) n => (q x : Amb n) :=
    continuous_subtype_val.comp (continuous_apply x)
  refine (continuous_single (A := fun _ : Site R R => Amb n) x).comp ?_
  have hi : Continuous fun q : Config (Site R R) n =>
      inner ℝ (q x : Amb n) (EuclideanSpace.single j (1 : ℝ)) :=
    Continuous.inner hq continuous_const
  unfold Bg.spinProj
  exact continuous_const.sub (hi.smul hq)

private theorem smooth_clm (ℓ : ℂ →L[ℝ] ℝ) {f : Config (Site R R) n → ℂ}
    {D : Set (Config (Site R R) n)}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q => ℓ (f q)) (ambientChart D) := by
  refine (ℓ.contDiff.comp_contDiffOn hf).congr fun v hv => ?_
  obtain ⟨h0, -⟩ := hv
  simp [normalizedExtension, h0]

private theorem continuousOn_complexSiteSq {f : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ)))
    (x : Site R R) :
    ContinuousOn (fun q => complexSiteSq f q x) (chart τ) :=
  (continuousOn_siteDerivativeSq (smooth_clm Complex.reCLM hf) x).add
    (continuousOn_siteDerivativeSq (smooth_clm Complex.imCLM hf) x)

/-- The dual square along a continuous family of covectors. -/
private theorem continuousOn_dualSq_comp (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (d : Config (Site R R) n → ((Site R R → Amb n) →L[ℝ] ℝ)) (hd : ContinuousOn d (chart τ))
    (h2 : ContinuousOn (fun p : Config (Site R R) n × ((Site R R → Amb n) →L[ℝ] ℝ) =>
      dualSq p.1 (metric Kvel W p.1) p.2.toLinearMap) ((chart τ) ×ˢ univ)) :
    ContinuousOn (fun q => dualSq q (metric Kvel W q) (d q).toLinearMap) (chart τ) := by
  have h3 : ContinuousOn (fun q => (q, d q)) (chart τ) := continuousOn_id.prodMk hd
  have h4 : MapsTo (fun q => (q, d q)) (chart τ) ((chart τ) ×ˢ univ) :=
    fun q hq => ⟨hq, mem_univ _⟩
  have h5 := h2.comp h3 h4
  exact h5

private theorem continuousOn_dualSq {F : Config (Site R R) n → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ))) (Kvel : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      (1 / 2 : ℝ) * countSq v ≤ metric Kvel W q v) :
    ContinuousOn (fun q => dualSq q (metric Kvel W q) (derivative F q).toLinearMap)
      (chart τ) :=
  continuousOn_dualSq_comp Kvel W (derivative F) (continuousOn_derivative hF)
    (GradMetricDual.proof R n τ Kvel (1 / 2) (by norm_num) W hW).2

private theorem continuousOn_complexDualSq {f : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ))) (Kvel : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      countSq v / 2 ≤ metric Kvel W q v) :
    ContinuousOn (complexDualSq Kvel W f) (chart τ) := by
  have hW' : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      (1 / 2 : ℝ) * countSq v ≤ metric Kvel W q v := fun q hq v hv => by
    linarith [hW q hq v hv]
  exact (continuousOn_dualSq (smooth_clm Complex.reCLM hf) Kvel W hW').add
    (continuousOn_dualSq (smooth_clm Complex.imCLM hf) Kvel W hW')

/-- The coarse fields whose chords keep a margin from the chart boundary. -/
private def inner' (t : Tests) : Set (Config (Site R R) n) :=
  {q | ∀ e, chord q e ^ Compact.p ≤ 8 * t.T}

omit [NeZero R] in
private theorem isCompact_inner (t : Tests) : IsCompact (inner' (R := R) (n := n) t) := by
  have h : IsClosed (inner' (R := R) (n := n) t) := by
    rw [show inner' (R := R) (n := n) t = ⋂ e : Bond R, {q | chord q e ^ Compact.p ≤ 8 * t.T} by
      ext q; simp [inner']]
    exact isClosed_iInter fun e => isClosed_le
      ((CompactLaws.continuous_chord e).rpow_const fun _ => Or.inr (by norm_num [Compact.p]))
      continuous_const
  exact h.isCompact

omit [NeZero R] in
private theorem inner_subset (t : Tests) (ht : t.Valid) (hm : 8 * t.T < t.τ ^ Compact.p) :
    inner' (R := R) (n := n) t ⊆ chart t.τ := by
  intro q hq e
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  by_contra h
  exact (hm.trans_le (Real.rpow_le_rpow hτ.le (not_lt.mp h)
    (by norm_num [Compact.p]))).not_ge (hq e)

private theorem mem_inner {t : Tests} {q : Config (Site R R) n}
    (hq : Ecut t.rate q < 8 * t.T) : q ∈ inner' t := fun e =>
  (CompactLaws.chord_rpow_le_ecut t.rate q e).trans hq.le

private theorem ae_omitted_inner {t : Tests} {b : ℝ}
    {U : Config (Site R R) n → ℝ} {D : Finset (Site R R)}
    (hm : Measurable (omittedWeight t b U D)) :
    ∀ᵐ q ∂omittedLaw t b U D, q ∈ inner' t := by
  refine (ae_withDensity_iff (hm.div_const _).ennreal_ofReal).2
    (Filter.Eventually.of_forall fun q hq => ?_)
  have h0 : omittedWeight t b U D q ≠ 0 := fun h0 => hq (by simp [h0])
  unfold omittedWeight at h0
  split_ifs at h0 with hc
  · exact mem_inner hc.2
  · exact (h0 rfl).elim

private theorem integrable_of_continuousOn_inner {t : Tests} (ht : t.Valid)
    (hm : 8 * t.T < t.τ ^ Compact.p) {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ inner' t) {F : Config (Site R R) n → ℝ}
    (hF : ContinuousOn F (chart t.τ)) : Integrable F μ := by
  have h := (hF.mono (inner_subset t ht hm)).integrableOn_compact (μ := μ) (isCompact_inner t)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

end Cost

/-! ### Histories -/

section History

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
  {D : ConditionalData g d} {h : StepData g.X g.Y g.Y g.TestLabel (d+1)}
  {C c₀ cPath : ℝ} {P : ℕ}

private theorem mem_memberList (γ : h.Collection) (w : h.Word) :
    w ∈ memberList γ ↔ ∃ j, γ j = Sum.inr w := by
  unfold memberList members
  simp only [List.mem_filterMap, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and,
    Sum.getRight?_eq_some_iff]
  exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, by rw [hj]; rfl, hj⟩⟩

private theorem erase_eq_inr {γ : h.Collection} {j k : g.TestLabel} {w : h.Word}
    (he : Collection.erase γ j k = Sum.inr w) : γ k = Sum.inr w := by
  unfold Collection.erase Function.update at he
  split_ifs at he with hk
  · subst hk
    exact absurd he (by simp)
  · exact he

/-- Erasing a history keeps validity and the closed supports. -/
private theorem erase_admissible {r : State g.X g.Y (d+1)} {γ : h.Collection}
    (ha : h.active ∅ r γ) (j : g.TestLabel) :
    Collection.Valid h.cap (Collection.erase γ j) ∧
      ∀ w ∈ memberList (Collection.erase γ j), r ∈ h.closedSupport w := by
  obtain ⟨-, hv, hg⟩ := ha
  refine ⟨⟨fun k w hk => hv.1 k w (erase_eq_inr hk),
    fun k l w w' hkl hk hl => hv.2 k l w w' hkl (erase_eq_inr hk) (erase_eq_inr hl)⟩,
    fun w hw => ?_⟩
  obtain ⟨k, hk⟩ := (mem_memberList _ _).1 hw
  exact subset_closure (hg w ((mem_memberList _ _).2 ⟨k, erase_eq_inr hk⟩)).2

private theorem active_of_weight_ne_zero {r : State g.X g.Y (d+1)} {γ : h.Collection}
    (hw : h.weight ∅ r γ ≠ 0) : h.active ∅ r γ := by
  classical
  by_contra ha
  refine hw ?_
  unfold StepData.weight
  exact ite_eq_right ha

/-- On a compact part of the chart the values of the test at all states which the histories
reconstruct are bounded. -/
private theorem exists_bound (F : Facts D h) (hprop : RuleProperties h C P c₀ cPath)
    (hsm : RuleSmooth h C P) {f : Config g.X (d+1) → ℂ}
    (hf : ContinuousOn f (chart D.tests.τ)) {K : Set (State g.X g.Y (d+1))} (hK : IsCompact K)
    (hKc : K ⊆ h.chart) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ K, ∀ γ : h.Collection, h.active ∅ r γ →
      ‖f (Collection.undo γ r).1‖ ≤ M ∧
        ∀ j, ‖f (Collection.undo (Collection.erase γ j) r).1‖ ≤ M := by
  obtain ⟨K', hK', hK'c, hundo⟩ := undo_compact h F.dim F.coarse hprop hsm K hK hKc
  have hsub : Prod.fst '' K' ⊆ chart D.tests.τ := by
    rintro _ ⟨r, hr, rfl⟩
    have := hK'c hr
    rw [F.chartEq] at this
    exact this
  obtain ⟨M, hM⟩ := (hK'.image continuous_fst).exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨max M 0, le_max_right _ _, fun r hr γ ha => ?_⟩
  have key (γ' : h.Collection) (hv : Collection.Valid h.cap γ')
      (hs : ∀ w ∈ memberList γ', r ∈ h.closedSupport w) :
      ‖f (Collection.undo γ' r).1‖ ≤ max M 0 :=
    (hM _ (mem_image_of_mem _ (hundo r hr γ' hv hs))).trans (le_max_left _ _)
  exact ⟨key γ ha.2.1 fun w hw => subset_closure (ha.2.2 w hw).2,
    fun j => key _ (erase_admissible ha j).1 (erase_admissible ha j).2⟩

/-- The states over a compact set of coarse fields on the support of the walls form a compact
part of the chart. -/
private theorem exists_residual_compact (F : Facts D h)
    {Kc : Set (Config g.Y (d+1))} (hKc : IsCompact Kc) (hsub : Kc ⊆ chart D.tests.τ) :
    ∃ K : Set (State g.X g.Y (d+1)), IsCompact K ∧ K ⊆ h.chart ∧
      ∀ V ∈ Kc, ∀ q, (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) →
        (q, V) ∈ K := by
  set S : Set (State g.X g.Y (d+1)) := univ ×ˢ Kc with hS
  have hSc : ContinuousOn (fun V x => (D.centres V x : Amb (d+1))) Kc :=
    (HistoryObservationKernel.continuousOn_of_normalizedExtension
      (U := fun V x => (D.centres V x : Amb (d+1))) F.centreSmooth.continuousOn).mono hsub
  have hres : ContinuousOn (fun r : State g.X g.Y (d+1) => fun x =>
      residualChord r.1 (D.centres r.2) x) S := by
    refine continuousOn_pi.2 fun x => ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · exact (continuous_subtype_val.comp
        ((continuous_apply x).comp continuous_fst)).continuousOn
    · exact (continuousOn_pi.1 hSc x).comp continuous_snd.continuousOn fun r hr => hr.2
  have hScl : IsClosed S := isClosed_univ.prod hKc.isClosed
  refine ⟨S ∩ (fun r => fun x => residualChord r.1 (D.centres r.2) x) ⁻¹'
    (univ.pi fun _ => Iic (2 * D.tests.σ)), ?_, ?_, ?_⟩
  · exact (isCompact_univ.prod hKc).of_isClosed_subset
      (hres.preimage_isClosed_of_isClosed hScl
        (isClosed_set_pi fun _ _ => isClosed_Iic)) inter_subset_left
  · rintro r ⟨hr, hm⟩
    have hq := (F.residual r.2 (hsub hr.2) r.1 fun x => hm x (mem_univ x)).1
    rw [F.chartEq]
    have hτ : 0 < D.tests.τ := F.valid.2.2.2.2.1
    exact fun e => (hq e).trans (by linarith)
  · exact fun V hV q hq => ⟨⟨mem_univ _, hV⟩, fun x _ => hq x⟩

/-- On the support of the walls over a point of the chart the reconstructed values of the
test are bounded. -/
private theorem exists_residual_bound (F : Facts D h) (hprop : RuleProperties h C P c₀ cPath)
    (hsm : RuleSmooth h C P) {f : Config g.X (d+1) → ℂ}
    (hf : ContinuousOn f (chart D.tests.τ)) {V : Config g.Y (d+1)}
    (hV : V ∈ chart D.tests.τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) →
      ∀ γ, h.active ∅ (q, V) γ → ‖f (Collection.undo γ (q, V)).1‖ ≤ M := by
  obtain ⟨K, hK, hKc, hmem⟩ := exists_residual_compact F (isCompact_singleton (x := V))
    (singleton_subset_iff.2 hV)
  obtain ⟨M, hM0, hM⟩ := exists_bound F hprop hsm hf hK hKc
  exact ⟨M, hM0, fun q hq γ ha => (hM _ (hmem V rfl q hq) γ ha).1⟩

/-- A bound for the history sum on the support of the walls bounds the quotient. -/
private theorem norm_residual_le (F : Facts D h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : State g.X g.Y (d+1) → h.Collection → E}
    (hΦ : StronglyMeasurable (Function.uncurry Φ)) {V : Config g.Y (d+1)}
    (hV : V ∈ chart D.tests.τ) {M : ℝ}
    (hb : ∀ q, (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) →
      ∀ γ, h.active ∅ (q, V) γ → ‖Φ (q, V) γ‖ ≤ M) :
    IntegrableOn (fun q => wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V))
        (chart D.tests.τ) (productUnif g.X (d+1)) ∧
      ‖(g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)⁻¹ •
        ∫ q in chart D.tests.τ, wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V)
          ∂productUnif g.X (d+1)‖ ≤ M := by
  have hchart := measurableSet_chartX (g := g) (d := d) D.tests.τ
  have hpt : ∀ q ∈ chart D.tests.τ,
      ‖wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V)‖ ≤
        M * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V := by
    intro q hq
    have hr := mem_chart_state F V hq
    rw [regularIntegrand_eq F, norm_smul, Real.norm_of_nonneg (wallWeight_nonneg _ _ _ _)]
    by_cases hres : ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ
    · have hs : ‖histSum h Φ (q, V)‖ ≤ h.Z ∅ (q, V) * M := by
        have hle := norm_integral_le_of_norm_le (μ := (h.weights ∅).reference)
          (f := fun γ => h.weight ∅ (q, V) γ • Φ (q, V) γ) ((F.integrable _ hr).mul_const M)
          (Filter.Eventually.of_forall fun γ => by
            rw [norm_smul, Real.norm_of_nonneg (F.nonneg _ hr γ)]
            by_cases h0 : h.weight ∅ (q, V) γ = 0
            · rw [h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hb q hres γ (active_of_weight_ne_zero h0))
                (F.nonneg _ hr γ))
        rw [integral_mul_const] at hle
        exact hle
      exact (mul_le_mul_of_nonneg_left hs (wallWeight_nonneg _ _ _ _)).trans_eq (by ring)
    · push Not at hres
      obtain ⟨x, hx⟩ := hres
      have hσ : 0 < D.tests.σ := F.valid.2.2.2.2.2.2.2.2.2.2.1
      have h0 : wallWeight D D.incoming.U D.centres q V = 0 := by
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
        refine ite_eq_right (not_lt.2 ?_)
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * D.tests.σ) hx.le 2
        nlinarith
      rw [h0]
      simp
  have hm : AEStronglyMeasurable
      (fun q => wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V))
      ((productUnif g.X (d+1)).restrict (chart D.tests.τ)) := by
    have h1 : StronglyMeasurable fun q =>
        wallWeight D (chartEnergy D) (fun _ => D.centres V) q V • histSum h Φ (q, V) :=
      ((measurable_wallWeight F (measurable_chartEnergy F)
        (measurable_const (a := D.centres V))).comp
          (measurable_const.prodMk measurable_id)).stronglyMeasurable.smul
        ((measurable_histSum F hΦ).comp_measurable
          (measurable_id.prodMk measurable_const))
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hchart] with q hq
    unfold wallWeight chartEnergy
    rw [indicator_of_mem hq]
  have hint := (F.factorIntegrable V hV).integrable.const_mul M
  refine ⟨hint.mono' hm ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hchart] with q hq using hpt q hq
  have hle := norm_integral_le_of_norm_le
    (f := fun q => wallWeight D D.incoming.U D.centres q V • histSum h Φ (q, V)) hint
    (by filter_upwards [ae_restrict_mem hchart] with q hq using hpt q hq)
  rw [integral_const_mul] at hle
  have hI := F.factorPos V hV
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hI.le, inv_mul_le_iff₀ hI, mul_comm _ M]
  exact hle

/-! ### The projected average -/

/-- The values of the test at the reconstructed spins. -/
private noncomputable def testValue (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (f : Config g.X (d+1) → ℂ) (r : State g.X g.Y (d+1)) (γ : h.Collection) : ℂ :=
  f (Collection.undo γ r).1

private theorem measurable_testValue (F : Facts D h) {f : Config g.X (d+1) → ℂ}
    (hf : Measurable f) : StronglyMeasurable (Function.uncurry (testValue h f)) :=
  (hf.comp F.undoMeas).stronglyMeasurable

private theorem projectedTest_eq (F : Facts D h) (f : Config g.X (d+1) → ℂ)
    (V : Config g.Y (d+1)) :
    projectedTest D h f V =
      (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)⁻¹ •
        ∫ q in chart D.tests.τ, wallWeight D D.incoming.U D.centres q V •
          histSum h (testValue h f) (q, V) ∂productUnif g.X (d+1) :=
  integral_residual F (testValue h f) V

private theorem integrable_history (F : Facts D h) (hprop : RuleProperties h C P c₀ cPath)
    (hsm : RuleSmooth h C P) {f : Config g.X (d+1) → ℂ} (hfm : Measurable f)
    (hf : ContinuousOn f (chart D.tests.τ)) {r : State g.X g.Y (d+1)} (hr : r ∈ h.chart) :
    Integrable (fun γ => h.weight ∅ r γ • testValue h f r γ) (h.weights ∅).reference := by
  obtain ⟨M, -, hM⟩ := exists_bound F hprop hsm hf (isCompact_singleton (x := r))
    (singleton_subset_iff.2 hr)
  have hm : Measurable (testValue h f r) :=
    (measurable_testValue F hfm).measurable.comp (measurable_const.prodMk measurable_id)
  refine ((F.integrable r hr).mul_const M).mono'
    ((measurable_weight_right F r).stronglyMeasurable.smul
      hm.stronglyMeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun γ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (F.nonneg r hr γ)]
  by_cases h0 : h.weight ∅ r γ = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hM r rfl γ (active_of_weight_ne_zero h0)).1
      (F.nonneg r hr γ)

/-- Each real linear component of the projected average is smooth on the chart. -/
private theorem smooth_component (F : Facts D h) (hprop : RuleProperties h C P c₀ cPath)
    (hsm : RuleSmooth h C P) {f : Config g.X (d+1) → ℂ} (hfm : Measurable f)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    (ℓ : ℂ →L[ℝ] ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun V => ℓ (projectedTest D h f V))
      (ambientChart (chart D.tests.τ)) := by
  have hfc : ContinuousOn f (chart D.tests.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hf.continuousOn
  set Zl : State g.X g.Y (d+1) → ℝ := fun r =>
    ∫ γ, h.weight ∅ r γ * ℓ (f (Collection.undo γ r).1) ∂(h.weights ∅).reference with hZl
  have hZ : SmoothOn Zl {r : State g.X g.Y (d+1) | r.1 ∈ chart D.tests.τ} := by
    have := smoothOn_average h F.dim F.coarse hprop hsm
      (f := fun q => ℓ (f q)) (W := chart D.tests.τ) (CompactLaws.isOpen_chart _)
      (smooth_clm ℓ hf) (fun r hr => by rw [F.chartEq] at hr; exact hr)
    rwa [F.chartEq] at this
  have hτ : 0 < D.tests.τ := F.valid.2.2.2.2.1
  let A : HistoryRegularIntegral.RegularData g (d+1) :=
    ⟨D.φ, D.tests, D.b, D.incoming.U, D.centres, Zl, D.tests.τ, D.tests.τ / 4, F.valid,
      by linarith, F.energySmooth, F.centreSmooth, hZ, F.residual⟩
  have hR := A.regular_smooth (by have := F.dim; omega)
  have hsmooth := (F.factorSmooth.inv fun v hv => ?_).mul hR
  swap
  · obtain ⟨h0, hm⟩ := hv
    rw [normalizedExtension, dite_eq_left h0]
    exact (F.factorPos _ hm).ne'
  refine hsmooth.congr fun v hv => ?_
  obtain ⟨h0, hm⟩ := hv
  simp only [normalizedExtension, dite_eq_left h0, A]
  set V : Config g.Y (d+1) := fun x => unitSpin (v x) (h0 x) with hVdef
  obtain ⟨M, -, hM⟩ := exists_residual_bound F hprop hsm hfc hm
  have hint := (norm_residual_le F (measurable_testValue F hfm) hm hM).1
  rw [projectedTest_eq F, map_smul, smul_eq_mul, ← ℓ.integral_comp_comm hint]
  congr 1
  · simp only [Pi.inv_apply, normalizedExtension, dite_eq_left h0]
    rfl
  unfold Grid.regularFactor
  refine setIntegral_congr_fun (measurableSet_chartX _) fun q hq => ?_
  have hr := mem_chart_state F V hq
  have hℓ : ℓ (histSum h (testValue h f) (q, V)) = Zl (q, V) := by
    rw [histSum, ← ℓ.integral_comp_comm (integrable_history F hprop hsm hfm hfc hr), hZl]
    simp only [map_smul, smul_eq_mul, testValue]
  simp only [map_smul, smul_eq_mul, hℓ]
  unfold wallWeight Grid.regularIntegrand
  ring

private theorem smooth_projectedTest (F : Facts D h) (hprop : RuleProperties h C P c₀ cPath)
    (hsm : RuleSmooth h C P) {f : Config g.X (d+1) → ℂ} (hfm : Measurable f)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (projectedTest D h f))
      (ambientChart (chart D.tests.τ)) := by
  have hre := smooth_component F hprop hsm hfm hf Complex.reCLM
  have him := smooth_component F hprop hsm hfm hf Complex.imCLM
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn him).mul
      (contDiffOn_const (c := Complex.I)))).congr fun v hv => ?_
  obtain ⟨h0, -⟩ := hv
  simp [normalizedExtension, h0, Complex.re_add_im]

private theorem measurable_indicator_projectedTest (F : Facts D h)
    {f : Config g.X (d+1) → ℂ} (hfm : Measurable f) :
    Measurable ((chart D.tests.τ).indicator (projectedTest D h f)) := by
  classical
  have hS : ContinuousOn D.centres (chart D.tests.τ) := by
    have h1 := HistoryObservationKernel.continuousOn_of_normalizedExtension
      (U := fun V x => (D.centres V x : Amb (d+1))) F.centreSmooth.continuousOn
    exact continuousOn_pi.mpr fun x =>
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_pi.mp h1 x)
  have hchart : MeasurableSet (chart D.tests.τ : Set (Config g.Y (d+1))) :=
    (CompactLaws.isOpen_chart _).measurableSet
  have : Nonempty (Sph (d+1)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  set c : Config g.X (d+1) := Classical.arbitrary _ with hc
  set T := (chart D.tests.τ).piecewise D.centres (fun _ => c) with hT
  have hTm : Measurable T := hS.measurable_piecewise continuousOn_const hchart
  have h1 := (measurable_quotient F hTm (measurable_testValue F hfm)).measurable.indicator hchart
  refine (show (chart D.tests.τ).indicator (projectedTest D h f) =
    (chart D.tests.τ).indicator (quotient D h (chartEnergy D) T (testValue h f)) from
    indicator_congr fun V hV => ?_) ▸ h1
  rw [projectedTest_eq F, quotient_chartEnergy F _ (piecewise_eq_of_mem _ _ _ hV)]

private theorem measurable_projectedTest (F : Facts D h) {f : Config g.X (d+1) → ℂ}
    (hfm : Measurable f) (hS : Measurable D.centres) : Measurable (projectedTest D h f) := by
  refine (show projectedTest D h f =
    quotient D h (chartEnergy D) D.centres (testValue h f) from funext fun V => ?_) ▸
    (measurable_quotient F hS (measurable_testValue F hfm)).measurable
  rw [projectedTest_eq F, quotient_chartEnergy F _ rfl]

/-! ### The removal costs -/

/-- The weight of the histories in a removal cost. -/
private noncomputable def removalWeight (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (u₀ : ℝ) (o : Option g.Y) : h.Word → ℝ :=
  match o with
  | none => fun _ => 1
  | some x => spatialWeight h x u₀

private noncomputable def removalValue (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (u₀ : ℝ) (o : Option g.Y) (f : Config g.X (d+1) → ℂ) (r : State g.X g.Y (d+1))
    (γ : h.Collection) : ℝ :=
  ∑ j, Sum.elim (fun _ => 0) (fun w => removalWeight h u₀ o w *
    ‖testValue h f r γ - testValue h f r (Collection.erase γ j)‖ ^ 2) (γ j)

private theorem historyRemoval_eq (u₀ : ℝ) (o : Option g.Y) (f : Config g.X (d+1) → ℂ)
    (r : State g.X g.Y (d+1)) :
    historyRemoval h u₀ o f r = ∫ γ, removalValue h u₀ o f r γ ∂h.π ∅ r := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  unfold removalValue
  rw [← Finset.sum_subset (Finset.subset_univ (members γ))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases γ j <;> cases o <;> rfl
  · intro j _ hj
    have : (γ j).isRight = false := by simpa [members] using hj
    cases hγ : γ j with
    | inl u => rfl
    | inr w => simp [hγ] at this

omit [LinearOrder g.TestLabel] in
private theorem removalWeight_bounds {u₀ : ℝ} (hu : 0 ≤ u₀) (o : Option g.Y) (w : h.Word) :
    0 ≤ removalWeight h u₀ o w ∧ removalWeight h u₀ o w ≤ 1 := by
  cases o with
  | none => exact ⟨zero_le_one, le_rfl⟩
  | some x =>
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg _))⟩

omit [LinearOrder g.TestLabel] in
/-- A function of a word is measurable if it is so for every shape. -/
private theorem measurable_word {ι β : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [MeasurableSpace β] {f : Sigma α → β} (hf : ∀ i, Measurable fun x => f ⟨i, x⟩) :
    Measurable f := fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => hf i hs

private theorem measurable_elim_mul {α W : Type*} [MeasurableSpace α] [MeasurableSpace W]
    {a : α → Unit ⊕ W} (ha : Measurable a) {c : W → ℝ} (hc : Measurable c) {k : α → ℝ}
    (hk : Measurable k) :
    Measurable fun x => Sum.elim (fun _ => (0 : ℝ)) (fun w => c w * k x) (a x) := by
  have h : (fun x => Sum.elim (fun _ => (0 : ℝ)) (fun w => c w * k x) (a x)) =
      fun x => Sum.elim (fun _ => (0 : ℝ)) c (a x) * k x := by
    funext x
    cases a x <;> simp
  rw [h]
  exact ((measurable_const.sumElim hc).comp ha).mul hk

omit [LinearOrder g.TestLabel] in
private theorem measurable_removalWeight (u₀ : ℝ) (o : Option g.Y) :
    Measurable (removalWeight h u₀ o) := by
  cases o with
  | none => exact measurable_const
  | some x =>
    exact measurable_word fun i => measurable_const
      (a := Real.exp (-u₀ * (i.1.biUnion fun j => (h.rules j).patch).sup (siteDist x)))

private theorem measurable_removalValue (F : Facts D h) (u₀ : ℝ) (o : Option g.Y)
    {f : Config g.X (d+1) → ℂ} (hfm : Measurable f) :
    StronglyMeasurable (Function.uncurry (removalValue h u₀ o f)) := by
  refine Measurable.stronglyMeasurable (Finset.measurable_fun_sum _ fun j _ => ?_)
  have hv := (measurable_testValue F hfm).measurable
  have he : Measurable fun p : State g.X g.Y (d+1) × h.Collection =>
      (p.1, Collection.erase p.2 j) :=
    measurable_fst.prodMk
      ((HistoryInverseEnergy.measurable_erase j).comp measurable_snd)
  have hK : Measurable fun p : State g.X g.Y (d+1) × h.Collection =>
      ‖testValue h f p.1 p.2 - testValue h f p.1 (Collection.erase p.2 j)‖ ^ 2 :=
    (hv.sub (hv.comp he)).norm.pow_const 2
  exact measurable_elim_mul ((measurable_pi_apply j).comp measurable_snd)
    (measurable_removalWeight u₀ o) hK

private theorem norm_removalValue_le {u₀ : ℝ} (hu : 0 ≤ u₀) (o : Option g.Y)
    {f : Config g.X (d+1) → ℂ} {r : State g.X g.Y (d+1)} {γ : h.Collection} {M : ℝ}
    (hb : ‖testValue h f r γ‖ ≤ M ∧
      ∀ j, ‖testValue h f r (Collection.erase γ j)‖ ≤ M) :
    ‖removalValue h u₀ o f r γ‖ ≤ ∑ _j : g.TestLabel, (M + M) ^ 2 := by
  refine norm_sum_le_of_le _ fun j _ => ?_
  cases γ j with
  | inl u => simpa using sq_nonneg (M + M)
  | inr w =>
    have hw := removalWeight_bounds hu o w
    rw [Sum.elim_inr, Real.norm_of_nonneg (mul_nonneg hw.1 (sq_nonneg _))]
    refine (mul_le_of_le_one_left (sq_nonneg _) hw.2).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hb.1 (hb.2 j))) 2

private theorem residualRemoval_eq (F : Facts D h) (u₀ : ℝ) (o : Option g.Y)
    (f : Config g.X (d+1) → ℂ) (V : Config g.Y (d+1)) :
    residualRemoval D h u₀ o f V =
      (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)⁻¹ •
        ∫ q in chart D.tests.τ, wallWeight D D.incoming.U D.centres q V •
          histSum h (removalValue h u₀ o f) (q, V) ∂productUnif g.X (d+1) := by
  rw [← integral_residual F]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => historyRemoval_eq _ _ _ _)

/-- A removal cost is integrable under every finite measure on the inner coarse fields. -/
private theorem integrable_residualRemoval (F : Facts D h)
    (hprop : RuleProperties h C P c₀ cPath) (hsm : RuleSmooth h C P)
    {f : Config g.X (d+1) → ℂ} (hfm : Measurable f) (hf : ContinuousOn f (chart D.tests.τ))
    {u₀ : ℝ} (hu : 0 ≤ u₀) (o : Option g.Y) (μ : Measure (Config g.Y (d+1)))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ V ∂μ, V ∈ inner' D.tests) :
    Integrable (residualRemoval D h u₀ o f) μ := by
  classical
  have hsub := inner_subset (R := g.coarse) (n := d+1) D.tests F.valid F.margin
  have hKi := isCompact_inner (R := g.coarse) (n := d+1) D.tests
  obtain ⟨K, hK, hKc, hmem⟩ := exists_residual_compact F hKi hsub
  obtain ⟨M, -, hM⟩ := exists_bound F hprop hsm hf hK hKc
  have hchart : MeasurableSet (chart D.tests.τ : Set (Config g.Y (d+1))) :=
    (CompactLaws.isOpen_chart _).measurableSet
  have hS : ContinuousOn D.centres (chart D.tests.τ) := by
    have h1 := HistoryObservationKernel.continuousOn_of_normalizedExtension
      (U := fun V x => (D.centres V x : Amb (d+1))) F.centreSmooth.continuousOn
    exact continuousOn_pi.mpr fun x =>
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_pi.mp h1 x)
  have : Nonempty (Sph (d+1)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  set c : Config g.X (d+1) := Classical.arbitrary _ with hc
  set T := (chart D.tests.τ).piecewise D.centres (fun _ => c) with hT
  have hTm : Measurable T := hS.measurable_piecewise continuousOn_const hchart
  have hQ := measurable_quotient F hTm (measurable_removalValue F u₀ o hfm)
  refine Integrable.of_bound (C := ∑ _j : g.TestLabel, (M + M) ^ 2)
    (hQ.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [hμ] with V hV
    rw [residualRemoval_eq F,
      quotient_chartEnergy F _ (piecewise_eq_of_mem _ _ _ (hsub hV))]
  · filter_upwards [hμ] with V hV
    rw [residualRemoval_eq F]
    refine (norm_residual_le F (measurable_removalValue F u₀ o hfm) (hsub hV)
      (M := ∑ _j : g.TestLabel, (M + M) ^ 2) fun q hq γ ha => ?_).2
    exact norm_removalValue_le hu o (hM _ (hmem V hV q hq) γ ha)

end History

/-! ### The theorem -/

/-- Everything which `GradProjectedRegularity.Stmt` asks, under its hypotheses, and measurability
of the projected average on all coarse fields if the centres are measurable
(P2:L3499–3503, L3553). -/
theorem repaired (d : ℕ) (hd : 2 ≤ d) (g : Grid) [LinearOrder g.TestLabel]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (θ : ℝ) (alloc : Allocation g) (C α c₀ cPath : ℝ) (P sStar : ℕ)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (f : Config g.X (d+1) → ℂ) (hfm : Measurable f)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ))) :
    let F := projectedTest D h f
    Measurable ((chart D.tests.τ).indicator F) ∧ (Measurable D.centres → Measurable F) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart D.tests.τ)) ∧
    ∀ Kvel W', (∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
      ∀ w, Tangent V w → countSq w / 2 ≤ metric Kvel W' V w) →
      costIntegrable D.tests (D.b*θ) Kvel (D.output θ) W' F ∧
      ∀ u₀ : ℝ, 0 < u₀ → u₀ ≤ α/16 →
        removalIntegrable D.tests (D.b*θ) (D.output θ)
          (fun o => residualRemoval D h u₀ o f) := by
  intro F
  obtain ⟨Fa, hprop, hsm⟩ := facts_of_input hd hin
  have hθ : 1/2 ≤ θ := hin.2.2.1
  have hfc : ContinuousOn f (chart D.tests.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hf.continuousOn
  have hFs := smooth_projectedTest Fa hprop hsm hfm hf
  refine ⟨measurable_indicator_projectedTest Fa hfm,
    measurable_projectedTest Fa hfm, hFs, fun Kvel W' hW => ?_⟩
  have hbθ : 0 < D.b * θ := mul_pos Fa.bpos (by linarith)
  have hIc : ContinuousOn (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z)
      (chart D.tests.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension Fa.factorSmooth.continuousOn
  have hUc : ContinuousOn (D.output θ) (chart D.tests.τ) :=
    ((hIc.log fun V hV => (Fa.factorPos V hV).ne').neg).div_const _
  obtain ⟨-, -, -, hprob, hae, -, hom⟩ := CompactLawGuards.proof (d+1) g.coarse Fa.dim
    Fa.coarse D.tests Fa.valid Fa.margin Fa.energyGuard (D.b*θ) (D.output θ) hbθ hUc
  have := hprob
  have hT : 0 < D.tests.T := Fa.valid.2.2.2.2.2.2.2.1
  have haec : ∀ᵐ V ∂compactLaw D.tests (D.b*θ) (D.output θ), V ∈ inner' D.tests := by
    filter_upwards [hae] with V hV
    exact mem_inner (hV.2.trans_le (by linarith))
  have haeo (E : Finset g.Y) :
      ∀ᵐ V ∂omittedLaw D.tests (D.b*θ) (D.output θ) E, V ∈ inner' D.tests :=
    ae_omitted_inner (hom E).1
  have hfin (E : Finset g.Y) :
      IsFiniteMeasure (omittedLaw D.tests (D.b*θ) (D.output θ) E) := (hom E).2.2
  refine ⟨⟨?_, fun x E => ?_⟩, fun u₀ hu _ => ⟨?_, fun o E => ?_⟩⟩
  · exact integrable_of_continuousOn_inner Fa.valid Fa.margin haec
      (continuousOn_complexDualSq hFs Kvel W' hW)
  · have := hfin E
    exact integrable_of_continuousOn_inner Fa.valid Fa.margin (haeo E)
      (continuousOn_complexSiteSq hFs x)
  · exact integrable_residualRemoval Fa hprop hsm hfm hfc hu.le none _ haec
  · have := hfin E
    exact integrable_residualRemoval Fa hprop hsm hfm hfc hu.le (some o) _ (haeo E)

/-- The conclusion of `GradProjectedRegularity.Stmt` with `F` measurable on all coarse fields,
under the single additional hypothesis that the centres are measurable. -/
theorem of_measurable_centres (d : ℕ) (hd : 2 ≤ d) (g : Grid) [LinearOrder g.TestLabel]
    (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (θ : ℝ) (alloc : Allocation g) (C α c₀ cPath : ℝ) (P sStar : ℕ)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (hS : Measurable D.centres)
    (f : Config g.X (d+1) → ℂ) (hfm : Measurable f)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ))) :
    let F := projectedTest D h f
    Measurable F ∧ ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F)
      (ambientChart (chart D.tests.τ)) ∧
    ∀ Kvel W', (∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
      ∀ w, Tangent V w → countSq w / 2 ≤ metric Kvel W' V w) →
      costIntegrable D.tests (D.b*θ) Kvel (D.output θ) W' F ∧
      ∀ u₀ : ℝ, 0 < u₀ → u₀ ≤ α/16 →
        removalIntegrable D.tests (D.b*θ) (D.output θ)
          (fun o => residualRemoval D h u₀ o f) := by
  intro F
  obtain ⟨-, h1, h2, h3⟩ := repaired d hd g D h θ alloc C α c₀ cPath P sStar hin f hfm hf
  exact ⟨h1 hS, h2, h3⟩

/-- The projected test of one step is measurable and smooth on the chart, with finite costs. -/
theorem proof : GradProjectedRegularity.Stmt := by
  intro d hd g _ D h θ alloc C α c₀ cPath P sStar hin f hfm hf
  obtain ⟨h0, -, h2, h3⟩ := repaired d hd g D h θ alloc C α c₀ cPath P sStar hin f hfm hf
  exact ⟨h0, h2, h3⟩

end SigmaModel.GradProjectedRegularity

end
