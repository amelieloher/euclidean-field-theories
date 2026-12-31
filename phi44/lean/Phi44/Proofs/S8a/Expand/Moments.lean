module

public import Phi44.Defs.S7.ReferenceLaw
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! Gaussian exponential moments for the reference field in Lemma 8.5, line 1836. -/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.Expand

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

private theorem map_refLaw_eval (h : (refCov b m N ν t).PosSemidef) (x : TorusSite N) :
    (refLaw b m N ν t).map (fun φ => φ x) =
      gaussianReal 0 (refCov b m N ν t x x).toNNReal := by
  rw [refLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval_multivariateGaussian h (i := x)).map_eq

private theorem refLaw_exp_linear (h : (refCov b m N ν t).PosSemidef)
    (x : TorusSite N) (a : ℝ) :
    Integrable (fun φ => Real.exp (a * φ x)) (refLaw b m N ν t) ∧
      (∫ φ, Real.exp (a * φ x) ∂refLaw b m N ν t) =
        Real.exp ((refCov b m N ν t x x) * a ^ 2 / 2) := by
  have hp : MeasurePreserving (fun φ : TorusField N => φ x) (refLaw b m N ν t)
      (gaussianReal 0 (refCov b m N ν t x x).toNNReal) :=
    ⟨by fun_prop, map_refLaw_eval h x⟩
  refine ⟨hp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal a), ?_⟩
  rw [← integral_map hp.measurable.aemeasurable (by fun_prop : AEStronglyMeasurable
    (fun z : ℝ => Real.exp (a * z)) ((refLaw b m N ν t).map (fun φ => φ x))), hp.map_eq]
  change mgf (fun z => z) _ a = _
  rw [mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, Real.coe_toNNReal _ (h.diag_nonneg (i := x))]

/-- The diagonal covariance bound controls the absolute exponential moment at any site. -/
public theorem refLaw_exp_abs (h : (refCov b m N ν t).PosSemidef)
    {D : ℝ} (hD : ∀ x, refCov b m N ν t x x ≤ D)
    (x : TorusSite N) (a : ℝ) :
    Integrable (fun φ => Real.exp (a * |φ x|)) (refLaw b m N ν t) ∧
      (∫ φ, Real.exp (a * |φ x|) ∂refLaw b m N ν t) ≤ 2 * Real.exp (D * a ^ 2 / 2) := by
  obtain ⟨hp, hp'⟩ := refLaw_exp_linear h x a
  obtain ⟨hn, hn'⟩ := refLaw_exp_linear h x (-a)
  have hdom (φ : TorusField N) :
      Real.exp (a * |φ x|) ≤ Real.exp (a * φ x) + Real.exp (-a * φ x) := by
    rcases le_total 0 (φ x) with hφ | hφ
    · rw [abs_of_nonneg hφ]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hφ, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hmajor : Integrable (fun φ => Real.exp (a * φ x) + Real.exp (-a * φ x))
      (refLaw b m N ν t) := hp.add hn
  have hc : Continuous (fun φ : TorusField N => Real.exp (a * |φ x|)) := by fun_prop
  have hi : Integrable (fun φ => Real.exp (a * |φ x|)) (refLaw b m N ν t) :=
    hmajor.mono' hc.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun φ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hdom φ)
  refine ⟨hi, (integral_mono hi hmajor hdom).trans ?_⟩
  rw [integral_add hp hn, hp', hn', neg_sq, ← two_mul]
  gcongr
  exact hD x

end Phi44.Proofs.Expand
