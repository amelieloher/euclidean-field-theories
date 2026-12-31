module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The fourth moment of a centred real Gaussian

Used for the fourth-moment bound for the martingale increments of Theorem D, Step 1 (paper line 4948).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44.Proofs.Generator.Ito

/-- The fourth moment `∫ x⁴ dN(0,1)`, as an element of `[0,∞]`. -/
@[expose] public noncomputable def ouGauss4 : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 1

public theorem ouGauss4_lt_top : ouGauss4 < ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  unfold ouGauss4
  have := h.lintegral_lt_top
  simpa [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] using this

/-- The fourth moment of a centred Gaussian of variance `v` is `ouGauss4 * v²`. -/
public theorem lintegral_enorm_pow_four_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 v = ouGauss4 * (v : ℝ≥0∞) ^ 2 := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => (NNReal.sqrt v : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have : ∀ x : ℝ, ‖(NNReal.sqrt v : ℝ) * x‖ₑ ^ 4 = (v : ℝ≥0∞) ^ 2 * ‖x‖ₑ ^ 4 := by
    intro x
    rw [enorm_mul, mul_pow]
    congr 1
    rw [show ‖(NNReal.sqrt v : ℝ)‖ₑ = ((NNReal.sqrt v : ℝ≥0) : ℝ≥0∞) from by
      rw [Real.enorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), ouGauss4, mul_comm]

end Phi44.Proofs.Generator.Ito
