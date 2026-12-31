module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Complex.Basic

/-!
# Splitting the bias of a density (for u.del.historyBias, u.del.residualBias, P2:L3810–3846)
General facts: the joint draw of a base law and a kernel, and the identity which writes
the bias of a density as the mean of the conditional covariance plus the covariance under
the base law of the conditional means.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDecomposition

variable {Q Γ : Type*} [MeasurableSpace Q] [MeasurableSpace Γ]

/-- Drawing `q` and then `γ` from the kernel at `q`, keeping both, is `μ ⊗ₘ K`. -/
theorem bind_map_prodMk_eq_compProd (μ : Measure Q) [SFinite μ] (K : Kernel Q Γ)
    [IsSFiniteKernel K] : μ.bind (fun q => (K q).map (fun γ => (q,γ))) = μ ⊗ₘ K := by
  rw [Measure.compProd_eq_comp_prod]
  congr 1
  funext q
  rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]

/-- The integral against a nonnegative real density. -/
theorem integral_withDensity_complex (ρ : Measure Q) {h : Q → ℝ} (hm : Measurable h)
    (h0 : ∀ z, 0 ≤ h z) (F : Q → ℂ) :
    ∫ z, F z ∂ρ.withDensity (fun z => ENNReal.ofReal (h z)) = ∫ z, (h z : ℂ) * F z ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (h0 z),Complex.real_smul]

/-- If a nonnegative density gives a probability measure, then it is integrable with
integral one. -/
theorem integrable_integral_eq_one {ρ : Measure Q} {h : Q → ℝ} (hm : Measurable h)
    (h0 : ∀ z, 0 ≤ h z)
    [IsProbabilityMeasure (ρ.withDensity (fun z => ENNReal.ofReal (h z)))] :
    Integrable h ρ ∧ ∫ z, h z ∂ρ = 1 := by
  have h1 : ∫⁻ z, ENNReal.ofReal (h z) ∂ρ = 1 := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ]
    exact measure_univ
  refine ⟨?_,?_⟩
  · refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Filter.Eventually.of_forall h0)).1 ?_
    rw [h1]
    exact ENNReal.one_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hm.aestronglyMeasurable,h1,ENNReal.toReal_one]

/-- The bias of the density `h` for a bounded test `F` is the mean over `μ` of the
covariance of `h` and `F` under the conditional law `π q`, plus the mean of the conditional
mass of `h` times the deviation of the conditional mean of `F`. -/
theorem bias_split (μ : Measure Q) [IsProbabilityMeasure μ] (K : Kernel Q Γ)
    [IsSFiniteKernel K] (π : Q → Measure Γ) (hπ : ∀ q, K q = π q)
    (hK : ∀ᵐ q ∂μ, IsProbabilityMeasure (π q)) {h : Q × Γ → ℝ} (hm : Measurable h)
    (h0 : ∀ z, 0 ≤ h z)
    [IsProbabilityMeasure ((μ ⊗ₘ K).withDensity (fun z => ENNReal.ofReal (h z)))]
    {F : Q × Γ → ℂ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) :
    (∫ z, F z ∂(μ ⊗ₘ K).withDensity (fun z => ENNReal.ofReal (h z))) -
        ∫ q, ∫ γ, F (q,γ) ∂π q ∂μ =
      (∫ q, ((∫ γ, (h (q,γ) : ℂ) * F (q,γ) ∂π q) -
          ((∫ γ, h (q,γ) ∂π q : ℝ) : ℂ) * ∫ γ, F (q,γ) ∂π q) ∂μ) +
        ∫ q, ((∫ γ, h (q,γ) ∂π q : ℝ) : ℂ) *
          ((∫ γ, F (q,γ) ∂π q) - ∫ q', ∫ γ, F (q',γ) ∂π q' ∂μ) ∂μ := by
  obtain rfl : π = fun q => K q := funext fun q => (hπ q).symm
  obtain ⟨hint,hone⟩ := integrable_integral_eq_one (ρ := μ ⊗ₘ K) hm h0
  have hFint : Integrable (fun z => (h z : ℂ) * F z) (μ ⊗ₘ K) :=
    hint.ofReal.mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hA : Integrable (fun q => ∫ γ, (h (q,γ) : ℂ) * F (q,γ) ∂K q) μ :=
    hFint.integral_compProd
  have hw : Integrable (fun q => ((∫ γ, h (q,γ) ∂K q : ℝ) : ℂ)) μ :=
    hint.integral_compProd.ofReal
  have hH : AEStronglyMeasurable (fun q => ∫ γ, F (q,γ) ∂K q) μ :=
    hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
  have hHM : ∀ᵐ q ∂μ, ‖∫ γ, F (q,γ) ∂K q‖ ≤ M := by
    filter_upwards [hK] with q hq
    simpa using norm_integral_le_of_norm_le_const (μ := K q)
      (Filter.Eventually.of_forall fun γ => hM (q,γ))
  have hwH := hw.mul_bdd hH hHM
  have hmass : ∫ q, ((∫ γ, h (q,γ) ∂K q : ℝ) : ℂ) ∂μ = 1 := by
    rw [integral_complex_ofReal,← Measure.integral_compProd hint,hone,Complex.ofReal_one]
  rw [integral_withDensity_complex _ hm h0,Measure.integral_compProd hFint,integral_sub hA hwH]
  simp only [mul_sub]
  rw [integral_sub hwH (hw.mul_const _),integral_mul_const,hmass,one_mul,sub_add_sub_cancel]

end SigmaModel.DelReverseDecomposition
