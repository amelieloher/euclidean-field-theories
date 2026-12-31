module

public import Phi44.Proofs.P1.Couple.LinkPrecision
public import Phi44.Proofs.S1011.Cov.SmoothingWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! Comparing the inverse covariance and the reference precision
using the per-wave bounds of (S4), at paper line 3320. -/

namespace Phi44.Proofs

open Matrix Complex

private theorem form_symbol_real {N : ℕ} [NeZero N] (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (a : TorusSite N → ℝ)
    (ha : ∀ j, covariance_complexMatrix A *ᵥ covariance_planeWave j =
      (a j : ℂ) • covariance_planeWave j) (v : TorusField N) :
    v ⬝ᵥ (A *ᵥ v) = (N : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite N, a j * ‖Phi44.torusFourier (fun x => (v x : ℂ)) j‖ ^ 2 := by
  have he (j x : TorusSite N) :
      ∑ y, (A x y : ℂ) * exp (wavePhase j y * I) = (a j : ℂ) * exp (wavePhase j x * I) :=
    congrFun (ha j) x
  apply Complex.ofReal_injective
  simp only [ofReal_mul, ofReal_sum, ofReal_inv, ofReal_pow, ofReal_natCast]
  simpa only [inv_pow, ofReal_pow] using ((torusFourier N).2.2.2 A (fun j => (a j : ℂ)) he).2 v

/-- A uniform symbol error bounds the reference-minus-actual precision as
a quadratic form. The two matrices use the same torus Fourier basis. -/
public theorem coupling_precision_form_of_symbol_error {N : ℕ} [NeZero N]
    (P R : Matrix (TorusSite N) (TorusSite N) ℝ) (p r : TorusSite N → ℝ)
    (hp : ∀ j, covariance_complexMatrix P *ᵥ covariance_planeWave j =
      (p j : ℂ) • covariance_planeWave j)
    (hr : ∀ j, covariance_complexMatrix R *ᵥ covariance_planeWave j =
      (r j : ℂ) • covariance_planeWave j)
    {ε : ℝ} (h : ∀ j, |p j - r j| ≤ ε) :
    FormLE (R - ε • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) P := by
  intro v
  have hpv := form_symbol_real P p hp v
  have hrv := form_symbol_real R r hr v
  have hparseval := (torusFourier N).2.2.1 (fun x => (v x : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← inv_pow] at hparseval
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hpv, hrv]
  have hv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp only [dotProduct, pow_two]
  rw [hv, hparseval, mul_left_comm ε, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (h j)).1]) (sq_nonneg _)

end Phi44.Proofs
