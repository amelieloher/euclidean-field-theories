module

public import SigmaModel.Proofs.Step.WindowRetained.GaussianWindow
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceSum
public import SigmaModel.Proofs.Step.WindowRetained.Truncation

/-! Sum the finite Wick identities with the retained powers of the coupling,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {Ω O : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The covariance is homogeneous separately in both arguments. -/
theorem integral_covariance_const_mul (a b : ℝ) (F G : Ω → ℝ) :
    integralCovariance μ (fun z => a * F z) (fun z => b * G z) =
      a * b * integralCovariance μ F G := by
  unfold integralCovariance
  have he : (fun z => (a * F z) * (b * G z)) = fun z => (a * b) * (F z * G z) := by
    funext z
    ring
  rw [he, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- A weighted sum of the coefficient identities is the mean of the truncated
single and the sum of truncated connected pairs. -/
theorem sum_wick_coefficients (B : Finset O) (Y : O) (g : ℝ) (N : ℕ)
    (F : O → ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hF : ∀ j < N, Integrable (F Y j) μ)
    (hc : ∀ j < N, c j = -(∫ z, F Y j z ∂μ) -
      (1 / 2 : ℝ) * ∑ Z ∈ B, ∑ p ∈ antidiagonal j,
        integralCovariance μ (F Y p.1) (F Z p.2)) :
    -(∑ j ∈ range N, g ^ j * c j) =
      (∫ z, ∑ j ∈ range N, g ^ j * F Y j z ∂μ) +
        (1 / 2 : ℝ) * ∑ Z ∈ B,
          ∑ p ∈ ((range N) ×ˢ (range N)).filter (fun p => p.1 + p.2 < N),
            integralCovariance μ (fun z => g ^ p.1 * F Y p.1 z)
              (fun z => g ^ p.2 * F Z p.2 z) := by
  rw [integral_weighted_sum μ (range N) (fun j => g ^ j) (F Y)
    (fun j hj => hF j (mem_range.mp hj))]
  rw [← Finset.sum_neg_distrib]
  have he (j : ℕ) (hj : j ∈ range N) :
      -(g ^ j * c j) = g ^ j * (∫ z, F Y j z ∂μ) +
        (1 / 2 : ℝ) * ∑ Z ∈ B, ∑ p ∈ antidiagonal j,
          integralCovariance μ (fun z => g ^ p.1 * F Y p.1 z)
            (fun z => g ^ p.2 * F Z p.2 z) := by
    rw [hc j (mem_range.mp hj)]
    simp_rw [integral_covariance_const_mul]
    have hpow : ∀ p ∈ antidiagonal j, g ^ p.1 * g ^ p.2 = g ^ j := by
      intro p hp
      rw [← pow_add, mem_antidiagonal.mp hp]
    have hp : ∀ Z, (∑ p ∈ antidiagonal j,
        g ^ p.1 * g ^ p.2 * integralCovariance μ (F Y p.1) (F Z p.2)) =
        g ^ j * ∑ p ∈ antidiagonal j, integralCovariance μ (F Y p.1) (F Z p.2) := by
      intro Z
      rw [mul_sum]
      exact sum_congr rfl (fun p hp => by rw [hpow p hp])
    simp_rw [hp, ← mul_sum]
    ring
  rw [sum_congr rfl he, sum_add_distrib, ← mul_sum]
  congr 1
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun Z _ => sum_antidiagonal_lt N _)

end SigmaModel.WindowRetained
