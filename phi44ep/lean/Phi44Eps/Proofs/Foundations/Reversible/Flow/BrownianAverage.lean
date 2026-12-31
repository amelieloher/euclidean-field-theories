module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianSemigroup
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianEstimates
import Phi44Eps.Proofs.Foundations.Reversible.Flow.FlowContinuity
import Phi44Eps.Proofs.Foundations.Reversible.Flow.EntropyCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded `C¹` tests along Brownian gradient diffusions

The average of a bounded test function over the diffusion, and its regularity.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

open Wiener

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

variable {f : EuclideanSpace ℝ ι → ℝ}

/-- A bounded measurable test is integrable at every starting point. -/
theorem gradientBrownian_integrable_bounded
    {Ψ : EuclideanSpace ℝ ι → ℝ} {hΨ : ContDiff ℝ 2 Ψ} {K : ℝ}
    {hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ}
    {t : ℝ≥0} (hf : Measurable f) (hb : ∃ B, ∀ x, ‖f x‖ ≤ B) :
    ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x) := by
  obtain ⟨B, hB⟩ := hb
  intro x
  exact semigroupIntegrableOfBound hf hB

/-- A bounded `C¹` test is integrable at every starting point. -/
theorem SemigroupC1b.gradientBrownian_integrable
    {Ψ : EuclideanSpace ℝ ι → ℝ} {hΨ : ContDiff ℝ 2 Ψ} {K : ℝ}
    {hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ}
    {t : ℝ≥0} (hf : SemigroupC1b f) :
    ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x) :=
  gradientBrownian_integrable_bounded hf.contDiff.continuous.measurable hf.bounded

/-- The expectation `P_t f` for tests integrable from every starting point. -/
@[expose] noncomputable def gradientBrownianAverage
    (t : ℝ≥0) (f : EuclideanSpace ℝ ι → ℝ)
    (_hf : ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ y, f y ∂gradientBrownianKernel Ψ hΨ K hess t x

/-- The Wiener-path expectation on the whole carrier of the Brownian average. -/
theorem gradientBrownianAverage_of_path_src (t : ℝ≥0)
    (hi : ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x))
    (x : EuclideanSpace ℝ ι) :
    let X (w : WienerPath ι) := gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) t
    Integrable (fun w => f (X w)) (wienerMeasure ι) ∧
      gradientBrownianAverage Ψ hΨ K hess t f hi x = ∫ w, f (X w) ∂wienerMeasure ι := by
  intro X
  have hX : AEMeasurable X (wienerMeasure ι) :=
    ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
      (continuous_const.prodMk (continuous_const_smul _))).measurable.aemeasurable
  have hk : gradientBrownianKernel Ψ hΨ K hess t x = (wienerMeasure ι).map X :=
    gradientBrownianKernel_apply Ψ hΨ K hess t x
  have hi' : Integrable f ((wienerMeasure ι).map X) := hk ▸ hi x
  refine ⟨hi'.comp_aemeasurable hX, ?_⟩
  rw [gradientBrownianAverage, hk]
  exact integral_map hX hi'.aestronglyMeasurable

theorem gradientBrownianAverage_of_path (_hf : Measurable f) (t : ℝ≥0)
    (hi : ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x))
    (x : EuclideanSpace ℝ ι) :
    gradientBrownianAverage Ψ hΨ K hess t f hi x =
      ∫ w, f (gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) t) ∂wienerMeasure ι :=
  (gradientBrownianAverage_of_path_src Ψ hΨ K hess t hi x).2

theorem gradientBrownianAverage_zero (hf : Measurable f)
    (hi : ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess 0 x)) :
    gradientBrownianAverage Ψ hΨ K hess 0 f hi = f := by
  funext x
  have he := (gradientBrownianSemigroup Ψ hΨ K hess).map_one
  change gradientBrownianKernel Ψ hΨ K hess 0 = Kernel.id at he
  unfold gradientBrownianAverage
  rw [he, Kernel.id_apply, integral_dirac' f x hf.stronglyMeasurable]

theorem gradientBrownianAverage_measurable (hf : Measurable f) (t : ℝ≥0)
    (hi : ∀ x, Integrable f (gradientBrownianKernel Ψ hΨ K hess t x)) :
    Measurable (gradientBrownianAverage Ψ hΨ K hess t f hi) :=
  hf.stronglyMeasurable.integral_kernel.measurable

theorem gradientBrownianAverage_norm_le (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (t : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    ‖gradientBrownianAverage Ψ hΨ K hess t f (gradientBrownian_integrable_bounded hf ⟨B, hB⟩) x‖
      ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono (semigroupIntegrableOfBound (μ := gradientBrownianKernel Ψ hΨ K hess t x)
      hf hB).norm (integrable_const B) hB)

theorem gradientBrownianAverage_add (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (s t : ℝ≥0) :
    let hi := gradientBrownian_integrable_bounded hf ⟨B, hB⟩
      (Ψ := Ψ) (hΨ := hΨ) (K := K) (hess := hess) (t := t)
    let Pt := gradientBrownianAverage Ψ hΨ K hess t f hi
    gradientBrownianAverage Ψ hΨ K hess (s + t) f (gradientBrownian_integrable_bounded hf ⟨B, hB⟩) =
      gradientBrownianAverage Ψ hΨ K hess s Pt (gradientBrownian_integrable_bounded
        (gradientBrownianAverage_measurable Ψ hΨ K hess hf t hi)
        ⟨B, gradientBrownianAverage_norm_le Ψ hΨ K hess hf hB t⟩) := by
  intro hi Pt
  funext x
  simp only [Pt, gradientBrownianAverage, gradientBrownianKernel_add]
  exact Kernel.integral_comp (semigroupIntegrableOfBound hf hB)

theorem gradientBrownianAverage_continuous_time (hf : Continuous f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : EuclideanSpace ℝ ι) :
    Continuous (fun t => gradientBrownianAverage Ψ hΨ K hess t f
      (gradientBrownian_integrable_bounded hf.measurable ⟨B, hB⟩) x) := by
  simp_rw [gradientBrownianAverage_of_path Ψ hΨ K hess hf.measurable]
  refine continuous_iff_continuousAt.2 fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const _)
    (ae_of_all _ fun w => (hf.comp (gradientDiffusionPath Ψ hΨ K hess x
      (Real.sqrt 2 • w)).continuous).continuousAt)
  · exact Eventually.of_forall fun s =>
      (hf.comp ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess s).comp
        (continuous_const.prodMk (continuous_const_smul _)))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => hB _

private noncomputable def brownianGradientIntegrand
    (f : EuclideanSpace ℝ ι → ℝ) (_hf : ContDiff ℝ 1 f)
    (t : ℝ≥0) (x : EuclideanSpace ℝ ι) (w : WienerPath ι) :
    EuclideanSpace ℝ ι :=
  let X (z : EuclideanSpace ℝ ι) := gradientDiffusionPath Ψ hΨ K hess z (Real.sqrt 2 • w) t
  (fderiv ℝ X x).adjoint (∇ f (X x))

private theorem brownianGradientIntegrand_measurable (hf : ContDiff ℝ 1 f)
    (t : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    Measurable (brownianGradientIntegrand Ψ hΨ K hess f hf t x) := by
  let X (z : EuclideanSpace ℝ ι) (w : WienerPath ι) :=
    gradientDiffusionPath Ψ hΨ K hess z (Real.sqrt 2 • w) t
  have hX : Continuous (Function.uncurry fun w z => X z w) :=
    (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
      (continuous_snd.prodMk ((continuous_const_smul _).comp continuous_fst))
  have hA := (measurable_fderiv_with_param ℝ hX).comp (measurable_prodMk_right (y := x))
  have hG := (Energy.contDiff_gradient hf (m := 0) (by simp)).continuous
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    ((ContinuousLinearMap.adjoint.continuous.measurable.comp hA).prodMk
      (hG.comp (hX.comp (continuous_id.prodMk continuous_const))).measurable)

private theorem brownianGradientIntegrand_norm_le (hf : ContDiff ℝ 1 f) {D : ℝ}
    (hD : ∀ x, ‖∇ f x‖ ≤ D) (t : ℝ≥0) (x : EuclideanSpace ℝ ι) (w : WienerPath ι) :
    ‖brownianGradientIntegrand Ψ hΨ K hess f hf t x w‖ ≤ Real.exp (K * (t : ℝ)) * D := by
  unfold brownianGradientIntegrand
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul (semigroupFDeriv_flow_norm Ψ hΨ K hess _ _ _) (hD _) (norm_nonneg _)
    (Real.exp_pos _).le

private theorem gradientBrownianAverage_gradient_of_path (hf : SemigroupC1b f)
    (t : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    ∇ (gradientBrownianAverage Ψ hΨ K hess t f
      hf.gradientBrownian_integrable) x =
      ∫ w, brownianGradientIntegrand Ψ hΨ K hess f hf.contDiff t x w ∂wienerMeasure ι := by
  have hg := (conditionalDerivativeFlow_brownian_gradient Ψ hΨ K hess t hf x).2.gradient
  change ∇ (gradientBrownianAverage Ψ hΨ K hess t f
      hf.gradientBrownian_integrable) x = _ at hg
  rw [hg, integral_map (continuous_const_smul _).measurable.aemeasurable]
  · rfl
  have hG := (Energy.contDiff_gradient hf.contDiff (m := 0) (by simp)).continuous
  have hc : Continuous (Function.uncurry fun w z => gradientDiffusionPath Ψ hΨ K hess z w t) :=
    (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp continuous_swap
  have hA := (measurable_fderiv_with_param ℝ hc).comp (measurable_prodMk_right (y := x))
  exact ((continuous_fst.clm_apply continuous_snd).measurable.comp
    ((ContinuousLinearMap.adjoint.continuous.measurable.comp hA).prodMk
      (hG.comp (hc.comp (continuous_id.prodMk continuous_const))).measurable)).aestronglyMeasurable

theorem gradientBrownianAverage_gradient_norm_le (hf : ContDiff ℝ 1 f)
    (hb : ∃ B, ∀ x, ‖f x‖ ≤ B) {D : ℝ} (hD : ∀ x, ‖∇ f x‖ ≤ D)
    (t : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    ‖∇ (gradientBrownianAverage Ψ hΨ K hess t f
      (gradientBrownian_integrable_bounded hf.continuous.measurable hb)) x‖ ≤ Real.exp (K * (t : ℝ)) * D := by
  rw [gradientBrownianAverage_gradient_of_path Ψ hΨ K hess ⟨hf, hb, ⟨D, hD⟩⟩]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := wienerMeasure ι)
      (ae_of_all _ (brownianGradientIntegrand_norm_le Ψ hΨ K hess hf hD t x)))

theorem gradientBrownianAverage_c1b (hf : SemigroupC1b f) (t : ℝ≥0) :
    SemigroupC1b (gradientBrownianAverage Ψ hΨ K hess t f
      hf.gradientBrownian_integrable) := by
  obtain ⟨B, hB⟩ := hf.bounded
  obtain ⟨D, hD⟩ := hf.grad_bounded
  refine ⟨?_, ⟨B, gradientBrownianAverage_norm_le Ψ hΨ K hess hf.contDiff.continuous.measurable hB t⟩,
    ⟨_, gradientBrownianAverage_gradient_norm_le Ψ hΨ K hess hf.contDiff hf.bounded hD t⟩⟩
  apply contDiff_one_iff_fderiv.2
  refine ⟨fun x => (conditionalDerivativeFlow_brownian_gradient Ψ hΨ K hess t hf x).2.differentiableAt, ?_⟩
  change Continuous (fun x => fderiv ℝ (gradientBrownianAverage Ψ hΨ K hess t f
      hf.gradientBrownian_integrable) x)
  simp_rw [← toDual_gradient, gradientBrownianAverage_gradient_of_path Ψ hΨ K hess hf t]
  apply (toDual ℝ _).continuous.comp
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (K * (t : ℝ)) * D)
    (Eventually.of_forall fun y => (brownianGradientIntegrand_measurable Ψ hΨ K hess hf.contDiff t y).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ (brownianGradientIntegrand_norm_le Ψ hΨ K hess hf.contDiff hD t y))
    (integrable_const _) (ae_of_all _ fun w => ?_)
  have hG := (Energy.contDiff_gradient hf.contDiff (m := 0) (by simp)).continuous
  exact ((ContinuousLinearMap.adjoint.continuous.comp
    (semigroupFDeriv_flow_continuous_space Ψ hΨ K hess (Real.sqrt 2 • w) t)).clm_apply
    (hG.comp ((continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
      (continuous_id.prodMk continuous_const)))).continuousAt

theorem gradientBrownianAverage_gradient_continuous_time (hf : SemigroupC1b f) (x : EuclideanSpace ℝ ι) :
    Continuous (fun t => ∇ (gradientBrownianAverage Ψ hΨ K hess t f
      hf.gradientBrownian_integrable) x) := by
  simp_rw [gradientBrownianAverage_gradient_of_path Ψ hΨ K hess hf]
  obtain ⟨D, hD⟩ := hf.grad_bounded
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine continuous_iff_continuousAt.2 fun t => ?_
  let T := (t : ℝ) + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (max K 0 * T) * D)
    (Eventually.of_forall fun s => (brownianGradientIntegrand_measurable Ψ hΨ K hess hf.contDiff s x).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun w => ?_)
  · have hs : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) < T :=
      NNReal.continuous_coe.continuousAt (Iio_mem_nhds (by dsimp [T]; linarith))
    filter_upwards [hs] with s hs
    exact ae_of_all _ fun w => (brownianGradientIntegrand_norm_le Ψ hΨ K hess hf.contDiff hD s x w).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_left K 0) hs.le s.2 (le_max_right _ _))) hD₀)
  · have hG := (Energy.contDiff_gradient hf.contDiff (m := 0) (by simp)).continuous
    exact ((ContinuousLinearMap.adjoint.continuous.comp
      (semigroupFDeriv_flow_continuous_time Ψ hΨ K hess (Real.sqrt 2 • w) x)).clm_apply
      (hG.comp (gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w)).continuous)).continuousAt

end Phi44Eps.Proofs.Reversible.Flow
