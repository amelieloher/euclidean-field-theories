module

public import SigmaModel.Statements.Bg.Gauss2.GaussInverse
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian coordinate moments for the inverse

The covariance at L3302 and the noise estimate at L3582–L3585 give the first and
second moment bounds used by the angle operator.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SigmaModel.Bg.GaussianInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance coords_isGaussian (P : Matrix ι ι ℝ) (m : ι → ℝ) :
    IsGaussian (gaussianCoords m P) := by
  change IsGaussian ((multivariateGaussian _ P).map
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)))
  infer_instance

theorem centered_mean (P : Matrix ι ι ℝ) :
    (∫ x, x ∂gaussianCoords (0 : ι → ℝ) P) = 0 := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  change (∫ x, x ∂(multivariateGaussian (0 : EuclideanSpace ℝ ι) P).map L) = 0
  rw [integral_map (f := fun x : ι → ℝ => x) L.continuous.measurable.aemeasurable
    continuous_id.aestronglyMeasurable]
  exact (L.toContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id).trans (by simp)

theorem coord_memLp (P : Matrix ι ι ℝ) (i : ι) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (fun x : ι → ℝ => x i) p (gaussianCoords 0 P) := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.proj_apply] using
    (IsGaussian.memLp_id (gaussianCoords (0 : ι → ℝ) P) p hp).continuousLinearMap_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)

/-- The first absolute coordinate moment is bounded by the standard deviation. -/
theorem coord_abs_moment_le {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (i : ι) :
    (∫ x, |x i| ∂gaussianCoords 0 P) ≤ Real.sqrt (P i i) := by
  let ν := gaussianCoords (0 : ι → ℝ) P
  have hsq : Integrable (fun x : ι → ℝ => x i ^ 2) ν :=
    (coord_memLp P i 2 (by simp)).integrable_sq
  have habs : Integrable (fun x : ι → ℝ => |x i|) ν :=
    ((coord_memLp P i 1 (by simp)).integrable le_rfl).norm
  have hi : (∫ x, x i ∂ν) = 0 := by
    let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (L.integral_comp_id_comm IsGaussian.integrable_id).trans (by simp [ν, centered_mean])
  have hv : (∫ x, x i ^ 2 ∂ν) = P i i := by
    rw [← variance_of_integral_eq_zero (X := fun x : ι → ℝ => x i)
      (measurable_pi_apply i).aemeasurable hi]
    change Var[fun x : ι → ℝ => x i;
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) P).map WithLp.ofLp] = _
    have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
    rw [variance_map (X := fun x : ι → ℝ => x i) (measurable_pi_apply i).aemeasurable
      hm.aemeasurable]
    exact variance_eval_multivariateGaussian hP i
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hP.diag_nonneg, ← hv]
  have h := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_Ici
    (ae_of_all ν fun x => abs_nonneg (x i)) habs
    (by simpa only [Function.comp_def, sq_abs] using hsq)
  simpa only [sq_abs] using h

end SigmaModel.Bg.GaussianInverse
