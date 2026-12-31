module

public import SigmaModel.Proofs.Grad.ProjectionVariance.Observation
public import SigmaModel.Proofs.Grad.ProjectionVariance.Output

/-!
# GradProjectionVariance (t.grad.project/variance, P2:L3592–3602)

The variance lost in one step is the mean over the output field of the variance of the
history average over the residual spins, and of the mean history variance. The first is
bounded by the residual Poincaré inequality and the block derivative of the history average
(`GradHistoryBlock`), the second by the unit removal form.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff

namespace SigmaModel

namespace GradProjectionVariance

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
  {D : ConditionalData g d} {h : StepData g.X g.Y g.Y g.TestLabel (d+1)}
  {θ : ℝ} {alloc : Allocation g} {C α c₀ cPath : ℝ} {P sStar : ℕ}

/-- The test and its site derivatives are bounded at the endpoints met by the reverse law. -/
private theorem exists_output_bounds
    (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    {f : Config g.X (d+1) → ℂ}
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f)
      (ambientChart (chart D.tests.τ))) :
    ∃ M : ℝ, ∀ V ∈ chart D.tests.τ, Ecut D.tests.rate V ≤ 3 * D.tests.T →
      ∀ᵐ q ∂compactResidual D V, (q, V) ∈ h.chart ∧ FieldBounds h f M (q, V) := by
  have obs' := obs
  obtain ⟨-, -, -, -, -, -, -, hg2, hrp, hrs, -, -, -, -⟩ := obs'
  have hT : 0 < D.tests.T := hg2.1.2.2.2.2.2.2.2.1
  have hchart := output_chart obs
  have hfstc : Prod.fst '' h.chart ⊆ chart D.tests.τ := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hchart] at hr
    exact hr
  set K₀ : Set (State g.X g.Y (d+1)) := {r | Ecut D.tests.rate r.2 ≤ 3 * D.tests.T ∧
      ∀ x, residualChord r.1 (D.centres r.2) x ≤ 2 * D.tests.σ} with hK₀
  have hK₀h : K₀ ⊆ h.chart := by
    rintro r ⟨hE, hr⟩
    rw [hchart]
    exact mem_chart_of_residual obs
      (HistoryTerminalData.mem_chart_of_Ecut_le hg2 (by linarith)) hr
  obtain ⟨M, -, hM⟩ := exists_bounds h hrp hrs ((continuousOn_of_smooth hfs).mono hfstc)
    (fun x => (continuousOn_siteSq hfs x).mono hfstc) (isCompact_endpoints obs) hK₀h
  refine ⟨M, fun V hV hE => (ae_compactResidual obs hV).mono fun q hq => ?_⟩
  have hr : (q, V) ∈ K₀ := ⟨hE, hq.2⟩
  exact ⟨hK₀h hr, fun γ hγ => hM _ hr γ hγ⟩

omit [LinearOrder g.TestLabel] in
/-- The squared site derivatives of the test at the fine law, against the gradient cost. -/
private theorem integral_siteSq_le {t : Tests} {b Kvel B : ℝ} (hB : 0 ≤ B)
    (hg : CutoffGuards (R := g.fine) (n := d+1) t) {U : Config g.X (d+1) → ℝ}
    {W : Matrix g.X g.X ℝ}
    (hW : ∀ q : Config g.X (d+1), q ∈ chart t.τ → ∀ v, Tangent q v →
      countSq v / 2 ≤ metric Kvel W q v ∧ metric Kvel W q v ≤ B * countSq v)
    (f : Config g.X (d+1) → ℂ) (hfi : costIntegrable t b Kvel U W f) :
    Integrable (fun q => ∑ x, complexSiteSq f q x) (compactLaw t b U) ∧
    0 ≤ gradientCost t b Kvel U W f ∧
    ∫ q, ∑ x, complexSiteSq f q x ∂compactLaw t b U ≤
      B * gradientCost t b Kvel U W f := by
  have hdual : Integrable (complexDualSq Kvel W f) (compactLaw t b U) := hfi.1
  have hae := ae_compactLaw hg b U
  have h1 : 0 ≤ ∫ q, complexDualSq Kvel W f q ∂compactLaw t b U :=
    integral_nonneg_of_ae <| hae.mono fun q hq => (sum_complexSiteSq_le_dual hB hW f hq.1).1
  have h2 : 0 ≤ omittedGradient t b U f := by
    refine Finset.sum_nonneg fun x _ => Real.sSup_nonneg ?_
    rintro _ ⟨E, -, rfl⟩
    exact integral_nonneg fun q => siteSq_nonneg f q x
  have hsm : Measurable fun q : Config g.X (d+1) => ∑ x, complexSiteSq f q x :=
    Finset.measurable_fun_sum _ fun x _ => measurable_siteSq f x
  have hle : ∀ᵐ q ∂compactLaw t b U,
      ∑ x, complexSiteSq f q x ≤ B * complexDualSq Kvel W f q :=
    hae.mono fun q hq => (sum_complexSiteSq_le_dual hB hW f hq.1).2
  have hi : Integrable (fun q => ∑ x, complexSiteSq f q x) (compactLaw t b U) := by
    refine (hdual.const_mul B).mono' hsm.aestronglyMeasurable (hle.mono fun q hq => ?_)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => siteSq_nonneg f q x)]
  refine ⟨hi, add_nonneg h1 h2, (integral_mono_ae hi (hdual.const_mul B) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2) hB

/-- The bookkeeping of the constants at the end of P2:L3601. -/
private theorem constants {B Bk b e P₀ Φ Rn Rs Ss : ℝ} (hB : 0 < B) (hBk : 0 < Bk)
    (hb : 1 ≤ b) (he0 : 0 ≤ e) (he : e ≤ 1) (hP₀ : 0 ≤ P₀) (hΦ : Φ ≤ B * P₀)
    (hRn : 0 ≤ Rn) (hRs : 0 ≤ Rs) (hRS : Rs ≤ Ss) :
    2 * Rn + B / b * (Bk * Φ + Bk * e * Rs) ≤
      (B * Bk * B + B * Bk + 2) * (P₀ / b + (Rn + Ss)) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hSs : 0 ≤ Ss := hRs.trans hRS
  have hA : B / b * (Bk * Φ) ≤ B * Bk * B * (P₀ / b) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ hBk.le)
      (div_nonneg hB.le hb0.le)).trans_eq ?_
    ring
  have hE : B / b * (Bk * e * Rs) ≤ B * Bk * Ss := by
    have h1 : Bk * e * Rs ≤ Bk * Ss :=
      mul_le_mul (mul_le_of_le_one_right hBk.le he) hRS hRs hBk.le
    refine (mul_le_mul (div_le_self hB.le hb) h1 (mul_nonneg (mul_nonneg hBk.le he0) hRs)
      hB.le).trans_eq ?_
    ring
  have hP : 0 ≤ P₀ / b := div_nonneg hP₀ hb0.le
  have hc1 : 0 ≤ B * Bk * B := by positivity
  have hc2 : 0 ≤ B * Bk := by positivity
  rw [mul_add]
  nlinarith [mul_nonneg hc1 (add_nonneg hRn hSs), mul_nonneg hc2 (add_nonneg hRn hP),
    mul_nonneg hc2 hRn, mul_nonneg hc2 hP]

end GradProjectionVariance

open GradProjectionVariance in
/-- t.grad.project/variance, P2:L3592–3602, from the block derivative of the history
average. -/
theorem GradProjectionVariance.proof_of (blk : GradHistoryBlock.Stmt) :
    GradProjectionVariance.Stmt := by
  intro d L hd _ C α c₀ cPath u₀ B Kvel hC hα hc₀ hcP hu₀ hu₀α hB _ P sStar
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨Bk, ck, bk, hBk, hck, hbk, hblk⟩ :=
    blk (d+1) hn C α c₀ cPath u₀ hC hα hc₀ hcP hu₀ hu₀α P sStar
  obtain ⟨bv, -, hvar⟩ := history_variance (d+1) hn C α c₀ cPath P sStar hC hα hc₀ hcP
  refine ⟨B*Bk*B + B*Bk + 2, max bk bv, by positivity, hbk.trans (le_max_left _ _), ?_⟩
  intro g _ D h θ alloc _ hb obs poin W hW f hfm hfs hfi U' F P₀ R₀ loss
  have obs' := obs
  obtain ⟨hlegal, -, -, -, hDb, -, hg1, hg2, hrp, hrs, hin, -, -, -⟩ := obs'
  have hR : 3 ≤ g.coarse := hlegal.1
  have hb1 : 1 ≤ D.b := hDb ▸ hrp.positive.2.1
  have hbk' : bk ≤ h.b := (le_max_left _ _).trans (hDb ▸ hb)
  have hbv' : bv ≤ h.b := (le_max_right _ _).trans (hDb ▸ hb)
  -- the history kernel and the disintegration of the step
  obtain ⟨κ, hκs, hκ⟩ := exists_lawKernel h hn hR hrp hrs
  set J : Kernel (State g.X g.Y (d+1)) (State g.X g.Y (d+1) × h.Collection) :=
    Kernel.id ×ₖ κ with hJdef
  have hJ (r : State g.X g.Y (d+1)) : J r = (h.π ∅ r).map (Prod.mk r) := by
    rw [hJdef, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hκ]
  obtain ⟨hXm, -, hfine, hμp, hres, K, hKfin, hKp, hKμ, hKV⟩ :=
    observation_law hd obs hC hc₀ hcP J hJ
  set μ := compactLaw D.tests (D.b*θ) U' with hμ
  have hchart := output_chart obs
  obtain ⟨M, hM⟩ := exists_output_bounds obs hfs
  have hμae : ∀ᵐ V ∂μ, V ∈ chart D.tests.τ ∧ Ecut D.tests.rate V ≤ 3 * D.tests.T :=
    ae_compactLaw hg2 _ _
  have hgood : ∀ᵐ V ∂μ, IsProbabilityMeasure (K V) ∧ GoodOutput D h J f M V (K V) := by
    filter_upwards [hμae, hKp] with V hV hp
    exact ⟨hp, hres V hV.1, hKV V hV.1, hM V hV.1 hV.2⟩
  have hfsB : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f)
      (ambientChart (Prod.fst '' h.chart)) := by
    refine hfs.mono fun v ⟨hv, hm⟩ => ⟨hv, ?_⟩
    obtain ⟨r, hr, he⟩ := hm
    rw [hchart] at hr
    exact he ▸ hr
  have hblock := fun r (hr : r ∈ h.chart) =>
    hblk g.coarse hR g.X g.Y g.TestLabel h hbk' hrp hrs hin f hfm hfsB r hr
  -- the test at the input field
  set φ : State g.X g.Y (d+1) × h.Collection → ℂ := fun z => f (inputField h z) with hφ
  have hφm : Measurable φ := hfm.comp hXm
  have hMK : ∀ᵐ V ∂μ, ∀ᵐ z ∂K V, ‖φ z‖ ≤ M := hgood.mono fun V hV =>
    hV.2.ae hJ hn hR hrp hrs (measurableSet_le hφm.norm measurable_const)
      fun q _ hb γ hγ => (hb γ hγ).1
  obtain ⟨-, hWi, hsplit⟩ := variance_comp μ K hKp hφm M hMK
  rw [hKμ] at hsplit
  -- the lost variance is the mean variance under the reverse laws
  have hF : ∀ᵐ V ∂μ, (∫ z, φ z ∂K V) = F V := by
    filter_upwards [hgood, hMK] with V hV hb
    have := hV.1
    have hi : Integrable φ (K V) := Integrable.of_bound hφm.aestronglyMeasurable M hb
    have := hV.2.residual
    rw [hV.2.law] at hi ⊢
    rw [integral_comp_eq _ _ hi]
    refine integral_congr_ae (.of_forall fun q => ?_)
    dsimp only
    rw [Kernel.comap_apply, hJ,
      integral_map measurable_prodMk_left.aemeasurable hφm.aestronglyMeasurable]
    rfl
  have hloss : loss = ∫ V, ∫ z, ‖φ z - ∫ y, φ y ∂K V‖ ^ 2 ∂K V ∂μ := by
    have h1 : varL2 (compactLaw D.tests D.b D.incoming.U) f =
        ∫ z, ‖φ z - ∫ y, φ y ∂h.jointLaw‖ ^ 2 ∂h.jointLaw := by
      have hm : ∫ q, f q ∂h.jointLaw.map (inputField h) = ∫ z, φ z ∂h.jointLaw :=
        integral_map hXm.aemeasurable hfm.aestronglyMeasurable
      have hmm : Measurable fun q => ‖f q - ∫ z, φ z ∂h.jointLaw‖ ^ 2 :=
        (hfm.sub_const _).norm.pow_const 2
      unfold varL2
      rw [← hfine, hm, integral_map hXm.aemeasurable hmm.aestronglyMeasurable]
    have h2 : varL2 μ F =
        ∫ V, ‖(∫ z, φ z ∂K V) - ∫ W', ∫ z, φ z ∂K W' ∂μ‖ ^ 2 ∂μ := by
      unfold varL2
      rw [integral_congr_ae (show F =ᵐ[μ] fun V => ∫ z, φ z ∂K V from
        hF.mono fun V hV => hV.symm)]
      exact integral_congr_ae (hF.mono fun V hV => by simp only [hV])
    change varL2 (compactLaw D.tests D.b D.incoming.U) f - varL2 μ F = _
    rw [h1, h2, hsplit, add_sub_cancel_right]
  refine ⟨hloss ▸ integral_nonneg fun V => integral_nonneg fun z => sq_nonneg _, ?_⟩
  rw [hloss]
  -- the bound at each output field, and its integral
  set Φ : State g.X g.Y (d+1) × h.Collection → ℝ :=
    fun z => ∑ x, complexSiteSq f (inputField h z) x with hΦ
  have hsm : Measurable fun q : Config g.X (d+1) => ∑ x, complexSiteSq f q x :=
    Finset.measurable_fun_sum _ fun x _ => measurable_siteSq f x
  obtain ⟨hDi, hP₀0, hDle⟩ := integral_siteSq_le hB.le hg1 hW f hfi
  rw [← hfine] at hDi hDle
  have hΦi : Integrable Φ (K ∘ₘ μ) := by
    rw [hKμ]
    exact (integrable_map_measure hsm.aestronglyMeasurable hXm.aemeasurable).mp hDi
  have hΦμ := integrable_integral_comp μ K hΦi
  have hΦle : ∫ V, ∫ z, Φ z ∂K V ∂μ ≤ B * P₀ := by
    rw [← integral_comp_eq μ K hΦi, hKμ]
    rwa [integral_map hXm.aemeasurable hsm.aestronglyMeasurable] at hDle
  have hrμ (o : Option g.Y) := integrable_residualRemoval (u₀ := u₀) μ K hgood hJ hn hR
    hrp hrs hfm hu₀.le o
  have hbound : ∀ᵐ V ∂μ, ∫ z, ‖φ z - ∫ y, φ y ∂K V‖ ^ 2 ∂K V ≤
      2 * residualRemoval D h u₀ none f V +
        B / D.b * (Bk * (∫ z, Φ z ∂K V) +
          Bk * Real.exp (-ck * D.b) * ∑ o, residualRemoval D h u₀ (some o) f V) := by
    filter_upwards [hgood, hμae] with V hV hVc
    refine hV.2.variance_le hJ hn hR hrp hrs hfm hu₀.le
      (div_nonneg hB.le (zero_le_one.trans hb1)) (fun r hr => (hblock r hr).2.1) hchart
      (fun r hr => hvar g.coarse hR g.X g.Y g.TestLabel h hbv' hrp hrs hin f hfm
        (hfsB.continuousOn.comp (continuous_pi fun x => continuous_subtype_val.comp
          (continuous_apply x)).continuousOn
          (fun q hq => CompactLocalCentres.ambientChart_coe _ q hq) |>.congr
          fun q _ => (CompactLocalCentres.normalizedExtension_coe f q).symm)
        (fun x => (continuousOn_siteSq hfs x).mono <| by
          rintro _ ⟨s, hs, rfl⟩
          rw [hchart] at hs
          exact hs) r hr u₀)
      (fun r hr o => hDb.symm ▸ (hblock r hr).2.2.2.2 o) (poin V hVc.1)
  have hsum : Integrable (fun V => ∑ o, residualRemoval D h u₀ (some o) f V) μ :=
    integrable_finsetSum _ fun o _ => (hrμ (some o)).1
  have hmid : Integrable (fun V => Bk * (∫ z, Φ z ∂K V) +
      Bk * Real.exp (-ck * D.b) * ∑ o, residualRemoval D h u₀ (some o) f V) μ :=
    (hΦμ.const_mul Bk).add (hsum.const_mul _)
  have hrhs : Integrable (fun V => 2 * residualRemoval D h u₀ none f V +
      B / D.b * (Bk * (∫ z, Φ z ∂K V) +
        Bk * Real.exp (-ck * D.b) * ∑ o, residualRemoval D h u₀ (some o) f V)) μ :=
    ((hrμ none).1.const_mul 2).add (hmid.const_mul _)
  refine (integral_mono_ae hWi hrhs hbound).trans ?_
  rw [integral_add ((hrμ none).1.const_mul 2) (hmid.const_mul (B / D.b)),
    integral_const_mul, integral_const_mul,
    integral_add (hΦμ.const_mul Bk) (hsum.const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun o _ => (hrμ (some o)).1]
  -- the removal costs include the empty omission
  refine constants hB hBk hb1 (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hck.le) (zero_le_one.trans hb1)))
    hP₀0 hΦle (hrμ none).2 (Finset.sum_nonneg fun o _ => (hrμ (some o)).2)
    (Finset.sum_le_sum fun o _ => le_csSup (Set.finite_range _).bddAbove ⟨∅, ?_⟩)
  dsimp only
  rw [omittedLaw_empty hg2]

end SigmaModel

end
