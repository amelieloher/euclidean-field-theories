module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Gaussian averaging of the local envelope and the Wick subtraction at line 1836. -/

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace Phi44.Proofs.Expand

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

public theorem average_envelope {k : ℕ} {r B E : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (xs : Fin k → TorusSite N)
    (he : ∀ z, Integrable (fun φ => Real.exp |φ z|) μ)
    (hm : ∀ z, (∫ φ, Real.exp |φ z| ∂μ) ≤ E)
    {F : TorusField N → ℝ} (hF : Integrable F μ) (hdom : ∀ φ, |F φ| ≤ B * envGrowth r 1 xs φ) :
    |∫ φ, F φ ∂μ| ≤ B * (E * convexExpMass r) * env r 1 xs := by
  let W (x : TorusSite N) := Real.exp (-r * ∑ i, torusDist x (xs i))
  let K (x y : TorusSite N) := Real.exp (-r * torusDist x y)
  have heq (φ : TorusField N) : envGrowth r 1 xs φ =
      ∑ x, W x * ∑ z, K x z * Real.exp |φ z| := by
    simp only [envGrowth, Pi.one_apply, one_mul, Real.exp_add, W, K]
  have hi (x : TorusSite N) : Integrable (fun φ => ∑ z, K x z * Real.exp |φ z|) μ :=
    integrable_finsetSum _ fun z _ => (he z).const_mul _
  have henv : Integrable (fun φ => B * envGrowth r 1 xs φ) μ := by
    simp only [heq]
    exact (integrable_finsetSum _ fun x _ => (hi x).const_mul _).const_mul B
  calc
    _ ≤ ∫ φ, |F φ| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ φ, B * envGrowth r 1 xs φ ∂μ := integral_mono hF.abs henv hdom
    _ = B * ∑ x, W x * ∑ z, K x z * (∫ φ, Real.exp |φ z| ∂μ) := by
      simp only [heq, integral_const_mul, integral_finsetSum _ (fun x _ => (hi x).const_mul (W x)),
        integral_finsetSum _ (fun z _ => (he z).const_mul (K _ z))]
    _ ≤ B * ∑ x, W x * (E * convexExpMass r) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hB
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      calc
        _ ≤ ∑ z, K x z * E := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hm z) (Real.exp_nonneg _)
        _ = E * ∑ z, K x z := by rw [← sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (convex_sum_exp r hr x) hE
    _ = _ := by
      unfold env
      simp only [Pi.one_apply, one_mul, W, ← sum_mul]
      ring

variable {b m : ℕ} [NeZero b] {ν t : ℝ}

/-- The square of a linear form has the covariance quadratic as its Gaussian expectation. -/
public theorem refLaw_linear_square {d : TorusField N} (h : (refCov b m N ν t).PosSemidef) :
    Integrable (fun φ => (∑ y, d y * φ y) ^ 2) (refLaw b m N ν t) ∧
      (∫ φ, (∑ y, d y * φ y) ^ 2 ∂refLaw b m N ν t) = ∑ y, ∑ z, d y * refCov b m N ν t y z * d z := by
  let S := refCov b m N ν t
  let L : (TorusField N) →L[ℝ] ℝ := ∑ y, d y • ContinuousLinearMap.proj y
  let E : EuclideanSpace ℝ (TorusSite N) ≃L[ℝ] TorusField N := PiLp.continuousLinearEquiv 2 ℝ _
  let M := multivariateGaussian 0 S
  let ρ := refLaw b m N ν t
  have he : ρ = M.map E := rfl
  let _ : IsGaussian ρ := by
    rw [he]
    exact isGaussian_map_equiv E
  have hL (φ : TorusField N) : L φ = ∑ y, d y * φ y := by
    simp only [L, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hpos : Integrable (fun φ : TorusField N => (L φ) ^ 2) ρ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (IsGaussian.memLp_dual ρ L 2 (by simp)).integrable_norm_pow (p := 2) (by simp)
  have hmean (y : TorusSite N) : ∫ φ, φ y ∂ρ = 0 := by
    rw [he, integral_map E.continuous.aemeasurable (measurable_pi_apply y).aestronglyMeasurable]
    change (∫ x, x y ∂M) = _
    rw [← EuclideanSpace.coe_proj, ContinuousLinearMap.integral_comp_id_comm, integral_id_multivariateGaussian]
    · exact map_zero _
    · exact IsGaussian.integrable_id
  have hcov (y z : TorusSite N) :
      covariance (fun φ => φ y) (fun φ => φ z) ρ = S y z := by
    rw [he, covariance_map (measurable_pi_apply y).aestronglyMeasurable
      (measurable_pi_apply z).aestronglyMeasurable E.continuous.aemeasurable]
    exact covariance_eval_multivariateGaussian h y z
  have hi (y : TorusSite N) : Integrable (fun φ => d y * φ y) ρ :=
    (IsGaussian.integrable_dual ρ (ContinuousLinearMap.proj y)).const_mul _
  have hLp (y : TorusSite N) : MemLp (fun φ => d y * φ y) 2 ρ :=
    (IsGaussian.memLp_dual ρ (ContinuousLinearMap.proj y) 2 (by simp)).const_mul _
  have hLmean : ∫ φ, L φ ∂ρ = 0 := by
    simp only [hL, integral_finsetSum _ (fun y _ => hi y), integral_const_mul, hmean, mul_zero, sum_const_zero]
  refine ⟨by simpa only [hL] using hpos, ?_⟩
  simp only [← hL]
  rw [← show variance L ρ = (∫ φ, (L φ) ^ 2 ∂ρ) by
    rw [variance_eq_integral L.continuous.aemeasurable]
    change (∫ φ, (L φ - ∫ ψ, L ψ ∂ρ) ^ 2 ∂ρ) = _
    simp only [hLmean, sub_zero]]
  rw [← covariance_self L.continuous.aemeasurable]
  rw [show (L : TorusField N → ℝ) = _ from funext hL]
  simp only [covariance_fun_sum_fun_sum hLp hLp, covariance_const_mul_left,
    covariance_const_mul_right, hcov]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

end Phi44.Proofs.Expand
