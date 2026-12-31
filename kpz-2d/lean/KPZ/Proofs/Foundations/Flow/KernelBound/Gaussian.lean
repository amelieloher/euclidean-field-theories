module

public import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform Gaussian moment bounds for endpoint tests

The mask of the bridge and its endpoint derivatives affect the estimates only
through upper bounds on their norms in the white-noise Hilbert space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem lintegral_exp_eval (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) (a : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * ξ h ω)) ∂P) =
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2 * a ^ 2 / 2)) := by
  have hint : Integrable (fun ω => Real.exp (a * ξ h ω)) P :=
    (hξ.hasLaw_eval h).integrable_comp (integrable_exp_mul_gaussianReal a)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  change ENNReal.ofReal (mgf (ξ h) P a) = _
  simp only [mgf_gaussianReal (hξ.hasLaw_eval h), zero_mul, zero_add,
    Real.coe_toNNReal _ (sq_nonneg _)]

/-- The exponential of the absolute evaluation is bounded by the two Gaussian Laplace transforms. -/
theorem lintegral_exp_abs_eval_le (hξ : IsWhiteNoise l ξ P) {h : NoiseSpace l} {D : ℝ}
    (hD : ‖h‖ ≤ D) (a : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * |ξ h ω|)) ∂P) ≤
      ENNReal.ofReal (2 * Real.exp (D ^ 2 * a ^ 2 / 2)) := by
  have hm (r : ℝ) : Measurable (fun ω => ENNReal.ofReal (Real.exp (r * ξ h ω))) :=
    (ENNReal.measurable_ofReal.comp
      ((hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)).const_mul r).exp)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (a * ξ h ω)) +
        ENNReal.ofReal (Real.exp ((-a) * ξ h ω)) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rcases le_total 0 (ξ h ω) with hp | hn
      · rw [abs_of_nonneg hp]
        exact le_self_add
      · rw [abs_of_nonpos hn, mul_neg, ← neg_mul]
        exact le_add_self
    _ = ENNReal.ofReal (2 * Real.exp (‖h‖ ^ 2 * a ^ 2 / 2)) := by
      rw [lintegral_add_left (hm a), lintegral_exp_eval hξ, lintegral_exp_eval hξ, neg_sq,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
    _ ≤ _ := by
      gcongr

end KPZ.Foundations.KernelProof
