module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A function with a bounded derivative on an interval

The derivative is measurable because it is a derivative, so no continuity in the length is needed for Duhamel's formula (paper, line 3614).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

/-- A function with a bounded derivative is at most its initial value plus the integral of its derivative. -/
public theorem enorm_le_of_deriv {x₀ x K : ℝ} (hx : x₀ ≤ x) {φ φ' : ℝ → ℝ} (hd : ∀ r ∈ Icc x₀ x, HasDerivWithinAt φ (φ' r) (Icc x₀ x) r) (hb : ∀ r ∈ Icc x₀ x, |φ' r| ≤ K) :
    ‖φ x‖ₑ ≤ ‖φ x₀‖ₑ + ∫⁻ r in Ioc x₀ x, ‖φ' r‖ₑ := by
  have hd' (r : ℝ) (hr : r ∈ Ioo x₀ x) : HasDerivAt φ (φ' r) r := (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hm : AEStronglyMeasurable φ' (volume.restrict (Ioc x₀ x)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ((measurable_deriv φ).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using (hd' r hr).deriv
  have hi : IntervalIntegrable φ' volume x₀ x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    refine Integrable.of_bound hm K ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hb r (Ioc_subset_Icc_self hr)
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx (fun r hr => (hd r hr).continuousWithinAt) (fun r hr => (hd' r hr).hasDerivWithinAt) hi
  have h1 : φ x = φ x₀ + ∫ r in x₀..x, φ' r := by rw [h]; ring
  rw [h1, intervalIntegral.integral_of_le hx]
  exact (enorm_add_le _ _).trans (add_le_add_right (enorm_integral_le_lintegral_enorm _) _)

end Phi44Eps.Proofs.KernelEvolution
