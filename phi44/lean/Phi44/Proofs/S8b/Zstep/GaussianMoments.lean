module

public import Phi44.Defs.S7.ReferenceLaw
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # One-site Gaussian exponential moments (paper lines 2221 and 2241) -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44.Proofs

/-- A centred real Gaussian of variance at most (V) has an absolute
exponential moment bounded by (2exp(q^2 V/2)). -/
public theorem zstep_gaussian_exp_abs {q V : ℝ} {v : ℝ≥0} (hv : (v : ℝ) ≤ V) :
    Integrable (fun x : ℝ => Real.exp (q * |x|)) (gaussianReal 0 v) ∧
      (∫ x, Real.exp (q * |x|) ∂gaussianReal 0 v) ≤ 2 * Real.exp (V * q ^ 2 / 2) := by
  have hp := integrable_exp_mul_gaussianReal (μ := 0) (v := v) q
  have hm := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-q)
  have he (x : ℝ) : Real.exp (q * |x|) ≤ Real.exp (q * x) + Real.exp (-q * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hi : Integrable (fun x : ℝ => Real.exp (q * |x|)) (gaussianReal 0 v) :=
    (hp.add hm).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact he x)
  refine ⟨hi, (integral_mono hi (hp.add hm) he).trans ?_⟩
  have hmgf (t : ℝ) : (∫ x, Real.exp (t * x) ∂gaussianReal 0 v) =
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have hh := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
    simpa only [mgf, mul_comm t, zero_mul, zero_add] using hh
  change (∫ x, Real.exp (q * x) + Real.exp (-q * x) ∂gaussianReal 0 v) ≤ _
  rw [integral_add hp hm, hmgf, hmgf, neg_sq, ← two_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) (by norm_num))) (by norm_num)

/-- A site marginal of the reference has its covariance diagonal as its
variance. This transfers the one-dimensional exponential moment to the
reference law. -/
public theorem zstep_refLaw_site_exp_abs {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}
    {ν t q V : ℝ} (hC : (refCov b m N ν t).PosDef) (y : TorusSite N)
    (hy : refCov b m N ν t y y ≤ V) :
    Integrable (fun φ => Real.exp (q * |φ y|)) (refLaw b m N ν t) ∧
      (∫ φ, Real.exp (q * |φ y|) ∂refLaw b m N ν t) ≤ 2 * Real.exp (V * q ^ 2 / 2) := by
  have hmp : MeasurePreserving (fun φ : TorusField N => φ y) (refLaw b m N ν t)
      (gaussianReal 0 (refCov b m N ν t y y).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [refLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_eval_multivariateGaussian (μ := 0) (i := y) hC.posSemidef).map_eq
  have hy₀ : 0 ≤ refCov b m N ν t y y := hC.posSemidef.diag_nonneg
  have hf := zstep_gaussian_exp_abs (q := q)
    (show ((refCov b m N ν t y y).toNNReal : ℝ) ≤ V by
      simpa only [Real.coe_toNNReal _ hy₀] using hy)
  refine ⟨hmp.integrable_comp_of_integrable hf.1, ?_⟩
  have hh : (∫ x, Real.exp (q * |x|) ∂gaussianReal 0 (refCov b m N ν t y y).toNNReal) =
      (∫ φ, Real.exp (q * |φ y|) ∂refLaw b m N ν t) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [← hh]
  exact hf.2

end Phi44.Proofs
