module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Second derivative of the complex logarithm of a moment generating function

Used for `TiltAxialBound`, P2:L5276–5279: for a bounded variable the quadratic coefficient
of `log E exp(z Y)` at zero is the variance of `Y`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel
namespace TiltAxialBound

/-- The real part of the second derivative at zero of the logarithm of the complex moment
generating function of a bounded variable is its variance. -/
theorem iteratedDeriv_two_log_complexMGF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y) (C : ℝ) (hC : ∀ q, |Y q| ≤ C) :
    (iteratedDeriv 2 (fun z => Complex.log (complexMGF Y μ z)) 0).re = variance Y μ := by
  have hb : ∀ᵐ q ∂μ, ‖Y q‖ ≤ C := Eventually.of_forall fun q => by
    simpa [Real.norm_eq_abs] using hC q
  have hexp : integrableExpSet Y μ = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * C))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC q) (abs_nonneg _)
  have hmem (z : ℂ) : z.re ∈ interior (integrableExpSet Y μ) := by
    rw [hexp, interior_univ]
    exact Set.mem_univ _
  set H := complexMGF Y μ with hH
  have han : ∀ z, AnalyticAt ℂ H z := fun z => analyticAt_complexMGF (hmem z)
  have h0 : H 0 = 1 := by simp [hH, complexMGF]
  have hmoment (k : ℕ) : iteratedDeriv k H 0 = ((∫ q, Y q ^ k ∂μ : ℝ) : ℂ) := by
    rw [hH, iteratedDeriv_complexMGF (hmem 0), ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp)
  have h1 : deriv H 0 = ((∫ q, Y q ∂μ : ℝ) : ℂ) := by
    simpa [iteratedDeriv_one] using hmoment 1
  have h2 : deriv (deriv H) 0 = ((∫ q, Y q ^ 2 ∂μ : ℝ) : ℂ) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hmoment 2
  have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), H z ∈ Complex.slitPlane :=
    (han 0).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by rw [h0]; exact Complex.one_mem_slitPlane))
  have hlog : deriv (fun z => Complex.log (H z)) =ᶠ[𝓝 0] fun z => deriv H z / H z :=
    hslit.mono fun z hz => ((han z).differentiableAt.hasDerivAt.clog hz).deriv
  have hquot : HasDerivAt (fun z => deriv H z / H z)
      ((deriv (deriv H) 0 * H 0 - deriv H 0 * deriv H 0) / H 0 ^ 2) 0 :=
    (han 0).deriv.differentiableAt.hasDerivAt.div (han 0).differentiableAt.hasDerivAt
      (by rw [h0]; exact one_ne_zero)
  have hL : MemLp Y 2 μ := MemLp.of_bound hY.aestronglyMeasurable C hb
  rw [iteratedDeriv_succ, iteratedDeriv_one, hlog.deriv_eq, hquot.deriv, h0, h1, h2,
    variance_eq_sub hL]
  simp [← Complex.ofReal_mul, ← Complex.ofReal_sub, sq]

end TiltAxialBound
end SigmaModel
