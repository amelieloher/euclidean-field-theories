module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic

/-! Gaussian moments for the signed entry, including the fourth moment. -/

open MeasureTheory ProbabilityTheory

namespace KPZ.Skew

private theorem hasDerivAt_expGauss (v t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2))
      (v * t * Real.exp (v * t ^ 2 / 2)) t := by
  have h : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul v).div_const 2
    convert this using 1
    ring
  have := h.exp
  convert this using 1
  ring

private theorem deriv_mul_expGauss (v : ℝ) {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (v * t ^ 2 / 2)) =
      fun t => (p' t + p t * (v * t)) * Real.exp (v * t ^ 2 / 2) := by
  funext t
  rw [((hp t).fun_mul (hasDerivAt_expGauss v t)).deriv]
  ring

/-- The fourth moment of the centred real Gaussian `N(0, v)` is `3 v²`. -/
public theorem integral_pow_four_gaussianReal (v : NNReal) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hmgf : ∫ x, x ^ 4 ∂gaussianReal 0 v =
      iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 v)) 0 := by
    rw [iteratedDeriv_mgf_zero]
    · rfl
    · rw [integrableExpSet_fun_id_gaussianReal, interior_univ]
      exact Set.mem_univ _
  rw [hmgf, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  have s1 : deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) =
      fun t => (v * t) * Real.exp (v * t ^ 2 / 2) := by
    funext t
    exact (hasDerivAt_expGauss v t).deriv
  have s2 : deriv (fun t : ℝ => (v * t) * Real.exp (v * t ^ 2 / 2)) =
      fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
    rw [deriv_mul_expGauss (v := v) (p' := fun _ => (v : ℝ))
      (fun t => by simpa using (hasDerivAt_id t).const_mul (v : ℝ))]
    funext t
    ring
  have s3 : deriv (fun t : ℝ => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2)) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2) := by
    rw [deriv_mul_expGauss (v := v) (p' := fun t => 2 * v ^ 2 * t) (fun t => by
      have := ((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)
      convert this using 1
      ring)]
    funext t
    ring
  have s4 : deriv (fun t : ℝ => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2)) =
      fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * Real.exp (v * t ^ 2 / 2) := by
    rw [deriv_mul_expGauss (v := v) (p' := fun t => 3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) (fun t => by
      have := ((hasDerivAt_id t).const_mul (3 * (v : ℝ) ^ 2)).add
        ((hasDerivAt_pow 3 t).const_mul ((v : ℝ) ^ 3))
      convert this using 1
      · ext y
        rfl
      · norm_num
        ring)]
    funext t
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, s1, s2, s3,
    s4]
  simp

end KPZ.Skew
