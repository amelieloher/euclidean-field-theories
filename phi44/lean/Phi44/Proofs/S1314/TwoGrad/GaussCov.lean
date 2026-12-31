module

public import Phi44.Proofs.S1314.TwoGrad.GaussGap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The Gaussian Poincaré inequality for a Gaussian with covariance `S ≤ c`

Step 6 of Lemma 14.4 (paper lines 5313–5316) uses the Gaussian Poincaré inequality for the field `φ_i` given
`φ`, whose law is `N(Aφ, S)` with a covariance `S` bounded in operator norm. We prove it for every
`multivariateGaussian m S` with `S` positive semidefinite and `x ⬝ S x ≤ c |x|²`, by the affine change of
variables `z ↦ m + √S z` from the standard Gaussian, with the (rotation) proof ported from
`KPZ/Proofs/Sec05/Gauss/SpectralGap.lean` (`gauss_spectral_gap`).
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace Matrix MatrixOrder
open Matrix

namespace Phi44.Proofs.TwoGrad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square root of a positive semidefinite matrix, as a continuous linear map of the Euclidean space,
has operator norm at most `√c` when `S ≤ c`. -/
private theorem sqrt_clm_norm_sq_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ}
    (hc : ∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x)) (x : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
  set A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hA
  have hsa : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have h1 : ‖A x‖ ^ 2 = ⟪x, toEuclideanCLM (𝕜 := ℝ) S x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪A x, A x⟫ = ⟪x, (A * A) x⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]; rfl
    rw [this, hA, ← map_mul, CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  rw [h1, inner_toEuclideanCLM]
  have h2 : ‖x‖ ^ 2 = ofLp x ⬝ᵥ ofLp x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [h2]
  exact hc (ofLp x)

private theorem sqrt_clm_opNorm_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ} (h0 : 0 ≤ c)
    (hc : ∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have h := sqrt_clm_norm_sq_le hS hc x
  rw [← Real.sqrt_sq (norm_nonneg (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x)),
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul h0]
  exact Real.sqrt_le_sqrt h

/-- **Gaussian Poincaré inequality for `N(m, S)`** with `S ≤ c`, for a `C¹` function with bounded values and
derivative: `Var f ≤ (π²/8) c 𝔼‖∇f‖²`. -/
public theorem gauss_poincare_cov (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ}
    (h0 : 0 ≤ c) (hc : ∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : 0 ≤ K)
    (hf0 : ∀ x, ‖f x‖ ≤ K) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    Var[f; multivariateGaussian m S] ≤
      Real.pi ^ 2 / 8 * c * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂multivariateGaussian m S := by
  set A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hA
  have hAn : ‖A‖ ≤ Real.sqrt c := sqrt_clm_opNorm_le hS h0 hc
  set aff : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z => m + A z with haff
  have haffm : Measurable aff := by simp only [haff]; fun_prop
  have haffd : ∀ z, HasFDerivAt aff A z := fun z => by
    exact (A.hasFDerivAt (x := z)).const_add m
  have haffc : Continuous aff := by simp only [haff]; fun_prop
  have hmap : multivariateGaussian m S = (stdGaussian (EuclideanSpace ℝ ι)).map aff := rfl
  set F : EuclideanSpace ℝ ι → ℝ := f ∘ aff with hFdef
  have hFd : ∀ z, HasFDerivAt F ((fderiv ℝ f (aff z)).comp A) z := fun z =>
    ((hf.differentiable one_ne_zero (aff z)).hasFDerivAt).comp z (haffd z)
  have hFfd : ∀ z, fderiv ℝ F z = (fderiv ℝ f (aff z)).comp A := fun z => (hFd z).fderiv
  have hFc : ContDiff ℝ 1 F := by
    refine hf.comp ?_
    exact contDiff_const.add A.contDiff
  have hsq : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  set K' := K * (1 + Real.sqrt c) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hF0 : ∀ z, ‖F z‖ ≤ K' := fun z => by
    have := hf0 (aff z)
    simp only [hFdef, Function.comp]
    nlinarith [mul_nonneg hK hsq]
  have hF1 : ∀ z, ‖fderiv ℝ F z‖ ≤ K' := fun z => by
    rw [hFfd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul (hf1 (aff z)) hAn (norm_nonneg _) hK
    nlinarith [mul_nonneg hK hsq]
  have hgap := gauss_spectral_gap hFc hK'0 hF0 hF1
  have hfmem : MemLp f 2 (multivariateGaussian m S) := by
    refine memLp_of_bounded (a := -K) (b := K) (ae_of_all _ fun x => ?_)
      hf.continuous.aestronglyMeasurable 2
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hf0 x)
  have hcont : Continuous fun x => ‖fderiv ℝ f x‖ ^ 2 :=
    ((hf.continuous_fderiv one_ne_zero).norm).pow 2
  rw [hmap] at hfmem ⊢
  rw [variance_map hf.continuous.aemeasurable haffm.aemeasurable,
    integral_map haffm.aemeasurable hcont.aestronglyMeasurable]
  refine hgap.trans ?_
  have hle : ∀ z, ‖fderiv ℝ F z‖ ^ 2 ≤ c * ‖fderiv ℝ f (aff z)‖ ^ 2 := fun z => by
    rw [hFfd]
    have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ f (aff z)) A
    have h2 : ‖A‖ ^ 2 ≤ c := by
      calc ‖A‖ ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAn 2
        _ = c := Real.sq_sqrt h0
    calc ‖(fderiv ℝ f (aff z)).comp A‖ ^ 2 ≤ (‖fderiv ℝ f (aff z)‖ * ‖A‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖fderiv ℝ f (aff z)‖ ^ 2 * ‖A‖ ^ 2 := by ring
      _ ≤ ‖fderiv ℝ f (aff z)‖ ^ 2 * c := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hi1 : Integrable (fun z => ‖fderiv ℝ F z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine Integrable.of_bound (C := K' ^ 2) ?_ ?_
    · exact ((hFc.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hF1 z) 2
  have hi2 : Integrable (fun z => c * ‖fderiv ℝ f (aff z)‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine Integrable.of_bound (C := c * K ^ 2) ?_ ?_
    · exact (hcont.comp haffc).aestronglyMeasurable.const_mul c
    · filter_upwards with z
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf1 _) 2) h0
  have := integral_mono hi1 hi2 hle
  rw [integral_const_mul] at this
  have hpi : 0 ≤ Real.pi ^ 2 / 8 := by positivity
  calc Real.pi ^ 2 / 8 * ∫ x, ‖fderiv ℝ F x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ Real.pi ^ 2 / 8 * (c * ∫ z, ‖fderiv ℝ f (aff z)‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) :=
        mul_le_mul_of_nonneg_left this hpi
    _ = _ := by ring

end Phi44.Proofs.TwoGrad
