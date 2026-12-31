module

public import KPZ.Proofs.Foundations.FeynmanKacRegularity.Splitting
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import KPZ.Proofs.Sec05.Gauss.Config
import KPZ.Proofs.Foundations.Split.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique
import KPZ.Proofs.Common.GaussianTrace

/-!
# Moments of the Gaussian joining configuration

The first moment vanishes and the second moment contracts the configuration
Hessian to the sum of the planar slice Laplacians.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Laplacian WithLp
open scoped ENNReal RealInnerProductSpace

namespace KPZ.Foundations.FeynmanKacRegularity

variable {n : ℕ}

private noncomputable abbrev euclidean (n : ℕ) :=
  GaussianConfigSpace n

private noncomputable abbrev configEquiv (n : ℕ) : euclidean n ≃L[ℝ] Config n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Plane)

private theorem stdGaussianConfig_eq (n : ℕ) : stdGaussianConfig n = gaussianLaw n := by
  have he := (split_gaussian_density (0 : Plane) 1 one_ne_zero).symm
  simp only [NNReal.coe_one, Real.sqrt_one, zero_add, one_smul, sub_zero] at he
  change _ = (stdGaussian Plane).map id at he
  rw [Measure.map_id] at he
  simp only [stdGaussianConfig, gaussianLaw, he]

private theorem gaussian_toLp (n : ℕ) :
    MeasurePreserving (toLp 2 : Config n → euclidean n) (gaussianLaw n) (stdGaussian (euclidean n)) :=
  ⟨(configEquiv n).symm.continuous.measurable,
    (stdGaussianConfig_eq n) ▸ gauss_config_toLp n⟩

private theorem norm_config_le (g : euclidean n) : ‖ofLp g‖ ≤ ‖g‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun i => PiLp.norm_apply_le g i

public theorem integrable_gaussian_norm (n : ℕ) :
    Integrable (fun g : Config n => ‖g‖) (gaussianLaw n) := by
  have h := (gaussian_toLp n).integrable_comp_of_integrable
    (IsGaussian.integrable_id (μ := stdGaussian (euclidean n))).norm
  refine h.mono' continuous_norm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g)]
  exact norm_config_le (toLp 2 g)

public theorem integrable_gaussian_norm_sq (n : ℕ) :
    Integrable (fun g : Config n => ‖g‖ ^ 2) (gaussianLaw n) := by
  have h := (gaussian_toLp n).integrable_comp_of_integrable
    ((IsGaussian.memLp_id (stdGaussian (euclidean n)) 2 (by simp)).integrable_norm_pow'
      (p := 2))
  refine h.mono' (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_config_le (toLp 2 g)) 2

public theorem integral_gaussian_linear (L : Config n →L[ℝ] ℝ) :
    ∫ g, L g ∂gaussianLaw n = 0 := by
  let L' : StrongDual ℝ (euclidean n) := L.comp (configEquiv n).toContinuousLinearMap
  calc
    _ = ∫ g, L' g ∂stdGaussian (euclidean n) :=
      (gaussian_toLp n).integral_comp (configEquiv n).symm.toHomeomorph.measurableEmbedding L'
    _ = 0 := integral_strongDual_stdGaussian L'

private noncomputable def planarBasis : OrthonormalBasis (Fin 2) ℝ Plane :=
  EuclideanSpace.basisFun (Fin 2) ℝ

private noncomputable def spaceBasis (n : ℕ) :
    OrthonormalBasis (Σ _ : Fin n, Fin 2) ℝ (euclidean n) :=
  Pi.orthonormalBasis fun _ => planarBasis

private theorem update_eq_add_single (y : Config n) (i : Fin n) (z : Plane) :
    Function.update y i z = y + (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i) (z - y i) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [ContinuousLinearMap.single_apply]
  · simp [Function.update_of_ne h, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne h]

public theorem integral_gaussian_hessian {f : Config n → ℝ} (hf : ContDiff ℝ 2 f) (y : Config n) :
    ∫ g, iteratedFDeriv ℝ 2 f y ![g, g] ∂gaussianLaw n =
      ∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i) := by
  let L := (configEquiv n).toContinuousLinearMap
  let H := (iteratedFDeriv ℝ 2 f y).compContinuousLinearMap fun _ => L
  let B : euclidean n →L[ℝ] euclidean n →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (euclidean n) (euclidean n [×1]→L[ℝ] ℝ)
      (euclidean n →L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ (euclidean n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => euclidean n) ℝ H)
  have hB (g h : euclidean n) : B g h = iteratedFDeriv ℝ 2 f y ![L g, L h] := by
    change iteratedFDeriv ℝ 2 f y (fun i => L (Fin.cons (α := fun _ : Fin 2 => euclidean n) g (fun _ => h) i)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  calc
    _ = ∫ g, B g g ∂stdGaussian (euclidean n) := by
      rw [← (gaussian_toLp n).map_eq, integral_map (gaussian_toLp n).measurable.aemeasurable
        (show Continuous (fun g => B g g) from B.continuous.clm_apply continuous_id).aestronglyMeasurable]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      rw [hB]
      rfl
    _ = ∑ k, B (spaceBasis n k) (spaceBasis n k) := KPZ.gaussian_bilinear_trace _ _
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ planarBasis]
      apply Finset.sum_congr rfl
      intro j _
      let J := ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i
      let F : Config n → ℝ := fun z => f (y + z)
      have hF : ContDiff ℝ 2 F := hf.comp (contDiff_const.add contDiff_id)
      have he : (fun z : Plane => f (Function.update y i z)) =
          fun z => (F ∘ J) (z - y i) := funext fun z => congrArg f (update_eq_add_single y i z)
      simp only [he]
      have hsub : (fun z : Plane => (F ∘ J) (z - y i)) =
          fun z => (F ∘ J) (-(y i) + z) := by funext z; congr 1; abel
      rw [hsub, iteratedFDeriv_comp_add_left, neg_add_cancel, J.iteratedFDeriv_comp_right hF _ le_rfl]
      simp only [map_zero, F, iteratedFDeriv_comp_add_left, add_zero, hB, spaceBasis,
        Pi.orthonormalBasis_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      funext k
      fin_cases k <;> rfl

end KPZ.Foundations.FeynmanKacRegularity
