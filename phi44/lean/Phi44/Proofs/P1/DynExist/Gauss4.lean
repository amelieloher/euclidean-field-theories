module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw

/-!
# The fourth moment of a centred Gaussian

`∫ z⁴ d𝒩(0,v) = c₄ v²` with `c₄ = ∫ z⁴ d𝒩(0,1) < ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.DynExist

/-- The fourth moment of the standard Gaussian. -/
noncomputable def c4 : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 1

theorem c4_lt_top : c4 < ⊤ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  have h2 := h.lintegral_lt_top
  unfold c4
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h2
  simp only [id, Real.norm_eq_abs, pow_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem lintegral_pow_four_gaussian (v : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 v = ENNReal.ofReal ((v : ℝ) ^ 2) * c4 := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h1, lintegral_map (by fun_prop) (by fun_prop)]
  unfold c4
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, show (√(v : ℝ)) ^ 4 = ((v : ℝ)) ^ 2 by
    rw [show (√(v : ℝ)) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]]

end Phi44.Proofs.DynExist
