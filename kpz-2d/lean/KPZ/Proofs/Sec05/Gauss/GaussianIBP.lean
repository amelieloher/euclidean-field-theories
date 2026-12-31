module

public import KPZ.Proofs.Sec05.Gauss.GroundState
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
Integration by parts in Euclidean Gaussian measure. The identities also
apply to the test after subtracting its constant component.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ContDiff

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem gauss_density_measurable :
    Measurable (fun x : E => ENNReal.ofReal (gaussWave E x ^ 2)) :=
  ENNReal.measurable_ofReal.comp (gauss_wave_smooth.continuous.pow 2).measurable

public theorem gauss_weight_integrable {g : E → ℝ} (hg : Integrable g (stdGaussian E)) :
    Integrable (fun x => gaussWave E x ^ 2 * g x) := by
  rw [gauss_volume_density] at hg
  have H := (integrable_withDensity_iff_integrable_smul' gauss_density_measurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hg
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using H

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_density_dir_deriv (x v : E) :
    fderiv ℝ (fun y => gaussWave E y ^ 2) x v =
      -(gaussWave E x ^ 2) * inner ℝ x v := by
  have hw := (gauss_wave_smooth (E := E)).differentiable (by simp) x
  rw [(hw.hasFDerivAt.pow 2).fderiv]
  simp only [smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← inner_gradient_left, gauss_wave_gradient, real_inner_smul_left]
  ring

/-- Gaussian integration by parts along a constant direction. -/
public theorem gauss_integral_fderiv {f : E → ℝ} (hf : Differentiable ℝ f) (v : E)
    (hi : Integrable f (stdGaussian E))
    (h₁ : Integrable (fun x => fderiv ℝ f x v) (stdGaussian E))
    (h₂ : Integrable (fun x => inner ℝ x v * f x) (stdGaussian E)) :
    (∫ x, fderiv ℝ f x v ∂stdGaussian E) = ∫ x, inner ℝ x v * f x ∂stdGaussian E := by
  let ρ (x : E) := gaussWave E x ^ 2
  have hρ : Differentiable ℝ ρ :=
    (gauss_wave_smooth (E := E)).differentiable (by simp) |>.pow 2
  have hi₀ : Integrable (fun x => ρ x * f x) := gauss_weight_integrable hi
  have hi₁ : Integrable (fun x => ρ x * fderiv ℝ f x v) := gauss_weight_integrable h₁
  have hh (x : E) : fderiv ℝ ρ x v * f x = -(ρ x * (inner ℝ x v * f x)) := by
    unfold ρ
    rw [gauss_density_dir_deriv, neg_mul, neg_mul, mul_assoc]
  have hi₂ : Integrable (fun x => fderiv ℝ ρ x v * f x) := by
    simp_rw [hh]
    exact (gauss_weight_integrable h₂).neg
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₂ hi₁ hi₀
    (fun x _ => hρ x) (fun x _ => hf x)
  rw [gauss_wave_integral, gauss_wave_integral]
  change (∫ x, ρ x * fderiv ℝ f x v) = ∫ x, ρ x * (inner ℝ x v * f x)
  simpa only [hh, integral_neg, neg_neg] using he

/-- Gaussian integration by parts for divergence, with explicit integrability of
the field and its first derivatives against the Gaussian. -/
public theorem gauss_integral_divergence {B : E → E} (hB : Differentiable ℝ B)
    (hi : Integrable B (stdGaussian E))
    (h₁ : Integrable (fderiv ℝ B) (stdGaussian E))
    (h₂ : Integrable (fun x => ‖x‖ * ‖B x‖) (stdGaussian E)) :
    (∫ x, gaussDivergence B x ∂stdGaussian E) = ∫ x, inner ℝ x (B x) ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  let L (i : Fin (Module.finrank ℝ E)) := innerSL ℝ (b i)
  have he (x : E) : gaussDivergence B x =
      ∑ i, fderiv ℝ (fun y => L i (B y)) x (b i) := by
    unfold gaussDivergence
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have H := ((L i).hasFDerivAt.comp x (hB x).hasFDerivAt).fderiv
    exact (congrArg (fun D : E →L[ℝ] ℝ => D (b i)) H).symm
  have he₂ (x : E) : inner ℝ x (B x) = ∑ i, inner ℝ x (b i) * L i (B x) := by
    conv_lhs => rw [← b.sum_repr' (B x)]
    simp only [inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hI₀ (i : Fin (Module.finrank ℝ E)) : Integrable (fun y => L i (B y)) (stdGaussian E) :=
    (L i).integrable_comp hi
  have hI₁ (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => fderiv ℝ (fun y => L i (B y)) x (b i)) (stdGaussian E) := by
    let D : (E →L[ℝ] E) →L[ℝ] ℝ := (L i).comp (ContinuousLinearMap.apply ℝ E (b i))
    have hD (x : E) : fderiv ℝ (fun y => L i (B y)) x (b i) = D (fderiv ℝ B x) := by
      have H := ((L i).hasFDerivAt.comp x (hB x).hasFDerivAt).fderiv
      exact congrArg (fun l : E →L[ℝ] ℝ => l (b i)) H
    simp_rw [hD]
    exact D.integrable_comp h₁
  have hI₂ (i : Fin (Module.finrank ℝ E)) : Integrable
      (fun x => inner ℝ x (b i) * L i (B x)) (stdGaussian E) := by
    refine h₂.mono' ?_ ?_
    · exact (((continuous_id.inner continuous_const).mul
        ((L i).continuous.comp hB.continuous))).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have hbi : ‖b i‖ = 1 := b.norm_eq_one i
      have hs := abs_real_inner_le_norm x (b i)
      have ht := abs_real_inner_le_norm (b i) (B x)
      rw [hbi, mul_one] at hs
      rw [hbi, one_mul] at ht
      exact mul_le_mul hs ht (abs_nonneg _) (norm_nonneg _)
  simp_rw [he, he₂]
  rw [integral_finsetSum _ (fun i _ => hI₁ i), integral_finsetSum _ (fun i _ => hI₂ i)]
  exact Finset.sum_congr rfl fun i _ =>
    gauss_integral_fderiv ((L i).differentiable.comp hB) (b i) (hI₀ i) (hI₁ i) (hI₂ i)

end KPZ
