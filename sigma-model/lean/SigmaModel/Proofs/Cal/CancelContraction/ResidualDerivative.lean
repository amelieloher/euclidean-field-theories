module

public import SigmaModel.Proofs.Stiff.NinthDerivative.Integrand
public import SigmaModel.Defs.Grad.Lift

/-!
# Derivative of a tensor-valued residual average, P2:L4944
The tensor test is inserted into the compact fibre as a coordinate of the integrand.
Only continuity of the test is needed to differentiate the density.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.CalCancelContraction

open Compact Stiff Grad Bg
open HistoryRegularIntegral CompactMinimumTools RegularNinthDerivative

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

private abbrev CoarseField := g.Y → Amb (d+1)
private abbrev FineField := g.X → Amb (d+1)

private def kernelMass (R : Regular D) (v : CoarseField (g := g) (d := d)) : ℝ :=
  ∫ q : Config g.X (d+1), R.kernel (v, ambientConfig q) ∂productUnif g.X (d+1)

private theorem kernelMass_smooth (R : Regular D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kernelMass R)
      (ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ))) := by
  have _ := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have : IsProbabilityMeasure (productUnif g.X (d+1)) := by
    unfold productUnif
    infer_instance
  exact (compact_integral_on (productUnif g.X (d+1))
    (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)))
    (isOpen_ambientChart (X := g.X) (n := d+1) isOpen_univ) R.kernel_smooth
    (g := ambientConfig) (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
    (fun q => chart_ambient_coe _ (mem_univ q))).1

private def normalizedKernel (R : Regular D)
    (p : CoarseField (g := g) (d := d) × FineField (g := g) (d := d)) : ℝ :=
  R.kernel p / kernelMass R p.1

private theorem normalizedKernel_smooth (R : Regular D) :
    let U := ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) ∩
      {v | 0 < kernelMass R v}
    IsOpen U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (normalizedKernel R)
      (U ×ˢ ambientChart (univ : Set (Config g.X (d+1)))) := by
  intro U
  have hA := isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1) (2 * D.tests.τ))
  have hF := kernelMass_smooth R
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont := hF.continuousOn.continuousAt (hA.mem_nhds hx.1)
    exact inter_mem (hA.mem_nhds hx.1) (hcont.eventually (lt_mem_nhds hx.2))
  refine ⟨hU, ((R.kernel_smooth.mono (Set.prod_mono Set.inter_subset_left Subset.rfl)).div
    ((hF.mono Set.inter_subset_left).comp contDiffOn_fst fun _ hp => hp.1) ?_)⟩
  exact fun p hp => hp.1.2.ne'

private theorem integral_normalizedKernel (R : Regular D) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Config g.X (d+1) → E) (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * D.tests.τ))
    {p : CoarseField (g := g) (d := d)} (hp : ∀ y, p y ≠ 0)
    (hspin : (fun y => unitSpin (p y) (hp y)) = V) :
    (∫ q, normalizedKernel R (p, ambientConfig q) • F q ∂productUnif g.X (d+1)) =
      ∫ q, F q ∂compactResidual D V := by
  let μ := productUnif g.X (d+1)
  let T : Set (Config g.X (d+1)) := chart D.tests.τ
  let G := fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V
  let Z := g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V
  have hT := (isOpen_chart (R := g.fine) (n := d+1) D.tests.τ).measurableSet
  have hk (q : Config g.X (d+1)) : R.kernel (p, ambientConfig q) = T.indicator G q := by
    change R.kernel (p, fun x => (q x : Amb (d+1))) = _
    rw [R.kernel_spin _ hp, hspin]
  have hfactor : kernelMass R p = Z := by
    unfold kernelMass
    simp_rw [hk]
    exact integral_indicator hT
  have hpos : 0 < Z := by
    have h := (R.factor_eq hV).2
    unfold cutIntegrand at h
    rw [integral_indicator hT] at h
    exact h
  have hG : Continuous (T.indicator G) := R.continuous_cutIntegrand hV
  have hmeas : AEMeasurable (fun q => ENNReal.ofReal (G q / Z)) (μ.restrict T) := by
    refine (hG.measurable.div_const Z).ennreal_ofReal.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hT] with q hq
    rw [indicator_of_mem hq]
  have he : compactResidual D V = (μ.restrict T).withDensity
      (fun q => ENNReal.ofReal (G q / Z)) := rfl
  rw [he, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator hT]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change (R.kernel (p, ambientConfig q) / kernelMass R p) • F q = _
  rw [hfactor, hk]
  by_cases hq : q ∈ T
  · rw [indicator_of_mem hq, indicator_of_mem hq, ENNReal.toReal_ofReal]
    apply div_nonneg _ hpos.le
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (R.positive (q,V) ⟨hq,hV⟩).le)
      (Finset.prod_nonneg fun x _ => by unfold Tests.ξ; split <;> positivity)
  · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_div, zero_smul]

/-- At any coarse point in the chart the derivative of a continuous residual test
is evaluation against an integrable signed density, the same for every tensor test. -/
theorem derivative_residual_density (R : Regular D)
    (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * D.tests.τ)) (w : g.Y → Amb (d+1)) :
    ∃ ρ : Config g.X (d+1) → ℝ, Integrable ρ (productUnif g.X (d+1)) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : Config g.X (d+1) → E), Continuous F →
    let P := fun V' => ∫ q, F q ∂compactResidual D V'
    ContDiffAt ℝ 1 (normalizedExtension P) (ambientConfig V) ∧
      fderiv ℝ (normalizedExtension P) (ambientConfig V) w =
        ∫ q, ρ q • F q ∂productUnif g.X (d+1) := by
  let p := ambientConfig V
  let U := ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) ∩
    {v | 0 < kernelMass R v}
  let Q := ambientChart (univ : Set (Config g.X (d+1)))
  let K := normalizedKernel R
  let μ := productUnif g.X (d+1)
  have _ := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have : IsProbabilityMeasure μ := by dsimp [μ, productUnif]; infer_instance
  obtain ⟨hU, hs⟩ := normalizedKernel_smooth R
  have hQ : IsOpen Q := isOpen_ambientChart isOpen_univ
  have hmass : 0 < kernelMass R p := by
    unfold kernelMass
    change 0 < ∫ q : Config g.X (d+1), R.kernel (p, fun x => (q x : Amb (d+1)))
      ∂productUnif g.X (d+1)
    simp_rw [show ∀ q, R.kernel (p, fun x => (q x : Amb (d+1))) = cutIntegrand D V q from
      R.kernel_coe V]
    exact (R.factor_eq hV).2
  have hp : p ∈ U := ⟨chart_ambient_coe _ hV, hmass⟩
  have hq (q : Config g.X (d+1)) : ambientConfig q ∈ Q := chart_ambient_coe _ (mem_univ q)
  have hc : Continuous (ambientConfig (ι := g.X) (n := d+1)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  let ρ := fun q : Config g.X (d+1) => fderiv ℝ (fun y => K (y, ambientConfig q)) p w
  have hρ : Continuous ρ := by
    have h := continuousOn_section_jet (hU.prod hQ) hs 1
    have h' := continuousOn_univ.mp (h.comp
      (continuous_const.prodMk hc).continuousOn fun q _ => ⟨hp, hq q⟩)
    have he := (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (continuousMultilinearCurryFin1 ℝ (CoarseField (g := g) (d := d)) ℝ).continuous
    refine (he.comp h').congr fun q => ?_
    simp only [ρ, Function.comp_def, ContinuousLinearMap.apply_apply,
      continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rfl
  refine ⟨ρ, hρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  intro E _ _ _ F hF P
  let J := fun t : CoarseField (g := g) (d := d) × (FineField (g := g) (d := d) × E) =>
    K (t.1, t.2.1) • t.2.2
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (U ×ˢ (Q ×ˢ (univ : Set E))) :=
    (hs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ ht => ⟨ht.1, ht.2.1⟩)).smul (contDiff_snd.comp contDiff_snd).contDiffOn
  have hi := compact_integral_on μ hU (hQ.prod isOpen_univ) hJ
    (hc.prodMk hF) (fun q => ⟨hq q, mem_univ _⟩)
  let avg := fun v => ∫ q, J (v, (ambientConfig q, F q)) ∂μ
  have he : normalizedExtension P =ᶠ[𝓝 p] avg := by
    filter_upwards [hU.mem_nhds hp] with v hv
    have hv' := hv.1.choose
    rw [normalizedExtension_apply _ _ hv']
    change (∫ q, F q ∂compactResidual D (fun y => unitSpin (v y) (hv' y))) = _
    exact (integral_normalizedKernel R F _ hv.1.choose_spec hv' rfl).symm
  refine ⟨((hi.1.contDiffAt (hU.mem_nhds hp)).of_le (by simp)).congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  have hsec (q : Config g.X (d+1)) :
      fderiv ℝ (fun y => J (y, (ambientConfig q, F q))) p w = ρ q • F q := by
    have hk := (hs.contDiffAt ((hU.prod hQ).mem_nhds ⟨hp, hq q⟩)).comp p
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact congrArg (fun L : CoarseField (g := g) (d := d) →L[ℝ] E => L w)
      (((hk.differentiableAt (by simp)).hasFDerivAt.smul_const (F q)).fderiv)
  have hd := congrArg (fun L : ContinuousMultilinearMap ℝ
      (fun _ : Fin 1 => CoarseField (g := g) (d := d)) E => L (fun _ => w)) (hi.2 1 p hp)
  have hint : Integrable (fun z : Config g.X (d+1) =>
      iteratedFDeriv ℝ 1 (fun y => J (y, (ambientConfig z, F z))) p) μ := by
    have h := continuousOn_section_jet (hU.prod (hQ.prod isOpen_univ)) hJ 1
    have h' := continuousOn_univ.mp (h.comp
      (continuous_const.prodMk (hc.prodMk hF)).continuousOn
      (fun q _ => ⟨hp, hq q, mem_univ _⟩))
    exact h'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ContinuousMultilinearMap.integral_apply hint] at hd
  simpa only [iteratedFDeriv_one_apply, hsec] using hd

end
end SigmaModel.CalCancelContraction
