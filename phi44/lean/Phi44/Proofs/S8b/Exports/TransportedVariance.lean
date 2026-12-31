module

public import Phi44.Proofs.S1011.Cov.Transition
public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.Complex.Trigonometric

/-! The covariance comparison for the transported fields, paper line 2642. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped Matrix

private theorem spectral_entry_bound {N : ℕ} [NeZero N] (hf : TorusFourier.Stmt)
    (A B : Matrix (TorusSite N) (TorusSite N) ℝ) (V W : TorusSite N → ℝ)
    (hA : ∀ j x, ∑ y, (A x y : ℂ) * exp (wavePhase j y * I) =
      (V j : ℂ) * exp (wavePhase j x * I))
    (hB : ∀ j x, ∑ y, (B x y : ℂ) * exp (wavePhase j y * I) =
      (W j : ℂ) * exp (wavePhase j x * I)) (x y : TorusSite N) :
    |A x y - B x y| ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q| := by
  let c := ((N : ℂ) ^ 4)⁻¹
  let z (j : TorusSite N) (x : TorusSite N) := exp (wavePhase j x * I)
  let z' (j : TorusSite N) (y : TorusSite N) := exp (-(wavePhase j y * I))
  have he : ((A x y - B x y : ℝ) : ℂ) =
      c * ∑ j, ((V j - W j : ℝ) : ℂ) * z j x * z' j y := by
    rw [ofReal_sub, ((hf N).2.2.2 A _ hA).1 x y, ((hf N).2.2.2 B _ hB).1 x y]
    change c * (∑ j, (V j : ℂ) * z j x * z' j y) -
      c * (∑ j, (W j : ℂ) * z j x * z' j y) = _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [ofReal_sub]; ring
  have hc : ‖c‖ = ((N : ℝ) ^ 4)⁻¹ := by simp only [c, norm_inv, norm_pow, norm_natCast]
  have hz (j x : TorusSite N) : ‖z j x‖ = 1 := norm_exp_ofReal_mul_I _
  have hz' (j y : TorusSite N) : ‖z' j y‖ = 1 := by
    dsimp only [z']
    rw [← neg_mul, ← ofReal_neg]
    exact norm_exp_ofReal_mul_I _
  calc
    _ = ‖((A x y - B x y : ℝ) : ℂ)‖ := by rw [norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      rw [he, norm_mul, hc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      simp only [norm_mul, hz, hz', mul_one, norm_real, Real.norm_eq_abs, le_rfl]

private theorem transported_square_integral {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (hμ : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 μ)
    (a : TorusField N) :
    (∫ φ, (a ⬝ᵥ φ) ^ 2 ∂μ) =
      ∑ x, ∑ y, a x * a y * covariance_secondMoments μ x y := by
  classical
  have hi (x y : TorusSite N) :
      Integrable (fun φ => a x * a y * (φ x * φ y)) μ :=
    ((hμ x).integrable_mul (hμ y)).const_mul _
  have he (φ : TorusField N) :
      (a ⬝ᵥ φ) ^ 2 = ∑ x, ∑ y, a x * a y * (φ x * φ y) := by
    simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

/-- A row of the conditional-mean matrix transports the covariance difference
with a bound given by its squared row sum times the normalized mean symbol difference. -/
public theorem exports_transported_variance_error {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (hf : TorusFourier.Stmt) (hμ : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 μ)
    (B : Matrix (TorusSite N) (TorusSite N) ℝ) (V W : TorusSite N → ℝ)
    (hV : ∀ j x, ∑ y, (covariance_secondMoments μ x y : ℂ) * exp (wavePhase j y * I) =
      (V j : ℂ) * exp (wavePhase j x * I))
    (hW : ∀ j x, ∑ y, (B x y : ℂ) * exp (wavePhase j y * I) =
      (W j : ℂ) * exp (wavePhase j x * I))
    (a : TorusField N) :
    |(∫ φ, (a ⬝ᵥ φ) ^ 2 ∂μ) - a ⬝ᵥ (B *ᵥ a)| ≤
      (∑ x, |a x|) ^ 2 * (((N : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q|) := by
  let δ := ((N : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q|
  rw [transported_square_integral hμ]
  have hB : a ⬝ᵥ (B *ᵥ a) = ∑ x, ∑ y, a x * a y * B x y := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hB, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ x, ∑ y, |a x * a y * (covariance_secondMoments μ x y - B x y)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, |a x| * |a y| * δ := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (spectral_entry_bound hf (covariance_secondMoments μ) B V W hV hW x y) (by positivity)
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two, δ]

end Phi44.Proofs
