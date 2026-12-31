module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Ring

/-!
# The second and the fourth moment of a Gaussian variable

They are derivatives at zero of the moment generating function. A centred Gaussian variable has `E[Y⁴] = 3 E[Y²]²`, so its fourth cumulant is zero. This is what makes the field of Theorem D
not Gaussian (`paper/phi44eps.tex`, lines 301–321).
-/

namespace Phi44Eps.Proofs.TheoremD

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem gaussian_moments (m : ℝ) (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal m v) = m ^ 2 + v ∧
    (∫ x, x ^ 4 ∂gaussianReal m v) = m ^ 4 + 6 * v * m ^ 2 + 3 * (v : ℝ) ^ 2 := by
  let A (t : ℝ) := m + v * t
  let E (t : ℝ) := Real.exp (m * t + v * t ^ 2 / 2)
  have hA (t : ℝ) : HasDerivAt A v t := by
    simpa only [A, id_eq, mul_one] using (((hasDerivAt_id t).const_mul (v : ℝ)).const_add m)
  have hE (t : ℝ) : HasDerivAt E (A t * E t) t := by
    have hh := (((hasDerivAt_id t).const_mul m).add
      (((hasDerivAt_id t).pow 2).const_mul (v : ℝ) |>.div_const 2)).exp
    convert hh using 1
    · funext y
      simp only [E, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [A, E, Pi.add_apply, Pi.pow_apply, id_eq]
      ring
  have h1 : iteratedDeriv 1 E = fun t => A t * E t := by
    funext t
    rw [iteratedDeriv_one]
    exact (hE t).deriv
  have h2 : iteratedDeriv 2 E = fun t => ((v : ℝ) + A t ^ 2) * E t := by
    rw [iteratedDeriv_succ (n := 1), h1]
    funext t
    convert ((hA t).mul (hE t)).deriv using 1
    ring
  have h3 : iteratedDeriv 3 E = fun t => (3 * v * A t + A t ^ 3) * E t := by
    rw [iteratedDeriv_succ (n := 2), h2]
    funext t
    convert (((hA t).pow 2).const_add (v : ℝ) |>.mul (hE t)).deriv using 1
    simp only [Pi.pow_apply]
    ring
  have h4 : iteratedDeriv 4 E =
      fun t => (3 * (v : ℝ) ^ 2 + 6 * v * A t ^ 2 + A t ^ 4) * E t := by
    rw [iteratedDeriv_succ (n := 3), h3]
    funext t
    convert ((((hA t).const_mul (3 * (v : ℝ))).add ((hA t).pow 3)).mul (hE t)).deriv using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  have hG : 0 ∈ interior (integrableExpSet id (gaussianReal m v)) := by simp
  have hI (k : ℕ) : (∫ x, x ^ k ∂gaussianReal m v) = iteratedDeriv k E 0 := by
    rw [show E = mgf id (gaussianReal m v) from mgf_id_gaussianReal.symm]
    exact (iteratedDeriv_mgf_zero hG k).symm
  constructor
  · rw [hI, h2]
    simp [A, E, add_comm]
  · rw [hI, h4]
    simp only [A, E, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
      add_zero, Real.exp_zero, mul_one]
    ring

/-- The fourth moment of a centred Gaussian variable. -/
public theorem gaussian_fourth_moment (v : ℝ≥0) : ∫ y, y ^ 4 ∂gaussianReal 0 v = 3 * (∫ y, y ^ 2 ∂gaussianReal 0 v) ^ 2 := by
  rw [(gaussian_moments 0 v).1, (gaussian_moments 0 v).2]
  ring

end Phi44Eps.Proofs.TheoremD
