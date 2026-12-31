module

public import Phi44.Proofs.P1.OU.SampledHeatBand
import Phi44.Proofs.S1011.Cov.MomentumGeometry

/-!
# Annular support for the backward heat coefficients

An annulus for the continuum tests gives the corresponding grid
annulus. The bound also controls the rescaled time derivative.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- Every nonzero sampled coefficient lies in the corresponding
rescaled annulus of the torus momentum grid. -/
public theorem ou_sampled_annular_support (f : SchwartzTestFn) {a R : ℝ} (hR : 0 < R)
    (hSupport : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹)
    {j : TorusSite L} (hj : ouSampledCoeff f R j ≠ 0) :
    torusMomentumBZ j ∈ brillouinZone ∧ euclidNorm (torusMomentumBZ j) ∈ Icc (a / R) (a * R)⁻¹ := by
  refine ⟨(ou_sampled_coeff_cutoff f hR (fun q hq => (hSupport q hq).2) hj).1, ?_⟩
  have hh := hSupport _ (right_ne_zero_of_mul hj)
  rw [covariance_euclidNorm_smul, abs_of_pos hR] at hh
  exact ⟨(div_le_iff₀ hR).mpr (by simpa only [mul_comm] using hh.1),
    by rw [mul_inv, ← div_eq_mul_inv]
       exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hh.2)⟩

/-- On the annulus, differentiation of a coefficient profile multiplies
its energy by at most the square of the maximum backward heat rate. -/
public theorem ou_heat_derivative_budget {ι : Type*} (J : Finset ι) (R : ℝ)
    (d : ι → ℝ) (a : ι → ℂ) {D Q : ℝ}
    (hd : ∀ i ∈ J, d i ∈ Icc 0 D)
    (hQ : R ^ 2 * ∑ i ∈ J, ‖a i‖ ^ 2 ≤ Q ^ 2) :
    R ^ 2 * ∑ i ∈ J, ‖(d i : ℂ) * a i‖ ^ 2 ≤ (D * Q) ^ 2 := by
  calc
    _ ≤ R ^ 2 * (∑ i ∈ J, D ^ 2 * ‖a i‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i hi).1, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i hi).1 (hd i hi).2 2) (sq_nonneg _)
    _ = D ^ 2 * (R ^ 2 * ∑ i ∈ J, ‖a i‖ ^ 2) := by rw [← Finset.mul_sum]; ring
    _ ≤ (D * Q) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hQ (sq_nonneg _)

end Phi44.Proofs
