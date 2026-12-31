module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S7.Ref.Form

/-!
# The wave version of the infrared estimate

The bound on the nonzero bare waves in Proposition 8.22, paper line 2622,
follows by applying the real infrared bound to the two parts of the wave.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem exports_waveCoeff_laplacian (j x : TorusSite N) :
    ∑ y, ((-laplacian N) x y : ℂ) * waveCoeff j y =
      (omegaSymbol (torusMomentum j) : ℂ) * waveCoeff j x := by
  simp only [waveCoeff, Matrix.neg_apply, Complex.ofReal_neg, neg_mul]
  calc
    _ = - (((N : ℂ) ^ 2)⁻¹ * ∑ y, (laplacian N x y : ℂ) * formWave j y) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold formWave
      ring
    _ = _ := by
      rw [laplacian_formWave]
      unfold formWave
      ring

private theorem exports_waveCoeff_sum_zero {j : TorusSite N} (hj : j ≠ 0) :
    ∑ x, waveCoeff j x = 0 := by
  have he (x : TorusSite N) : wavePhase (0 : TorusSite N) x = 0 := by simp [wavePhase]
  have h := (torusFourier N).1 j 0
  simp only [he, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h
  rw [show (if j = 0 then (N : ℂ) ^ 4 else 0) = 0 by simp [hj]] at h
  simp only [waveCoeff, ← Finset.mul_sum, h, mul_zero]

/-- At every momentum with positive Laplacian symbol, the squared bare wave norm
is bounded by the reciprocal symbol, as at paper line 2622. -/
public theorem exports_wave_infrared (hIR : InfraredBound.Stmt) {mass g : ℝ} (hg : 0 < g)
    (hN : Even N) {j : TorusSite N} (hj : j ≠ 0) (hω : 0 < omegaSymbol (torusMomentum j)) :
    sqNorm (torusGibbs N mass g) (wave j) ≤ ENNReal.ofReal ((omegaSymbol (torusMomentum j))⁻¹) := by
  let ω := omegaSymbol (torusMomentum j)
  let a (x : TorusSite N) := (waveCoeff j x).re
  let d (x : TorusSite N) := (waveCoeff j x).im
  have ha₀ : ∑ x, a x = 0 := by
    simpa only [a, Complex.re_sum, Complex.zero_re] using congrArg Complex.re (exports_waveCoeff_sum_zero hj)
  have hd₀ : ∑ x, d x = 0 := by
    simpa only [d, Complex.im_sum, Complex.zero_im] using congrArg Complex.im (exports_waveCoeff_sum_zero hj)
  have ha : (-laplacian N) *ᵥ (ω⁻¹ • a) = a := by
    have h' : (-laplacian N) *ᵥ a = ω • a := by
      ext x
      simpa only [a, ω, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
        congrArg Complex.re (exports_waveCoeff_laplacian j x)
    rw [Matrix.mulVec_smul, h', smul_smul, inv_mul_cancel₀ hω.ne', one_smul]
  have hd : (-laplacian N) *ᵥ (ω⁻¹ • d) = d := by
    have h' : (-laplacian N) *ᵥ d = ω • d := by
      ext x
      simpa only [d, ω, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
        congrArg Complex.im (exports_waveCoeff_laplacian j x)
    rw [Matrix.mulVec_smul, h', smul_smul, inv_mul_cancel₀ hω.ne', one_smul]
  have hf (φ : TorusField N) : ‖wave j φ‖ₑ ^ 2 =
      ENNReal.ofReal ((a ⬝ᵥ φ) ^ 2) + ENNReal.ofReal ((d ⬝ᵥ φ) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    simp [wave, dotProduct, a, d, Complex.mul_re, Complex.mul_im, pow_two]
  have hma : Measurable (fun φ => ENNReal.ofReal ((a ⬝ᵥ φ) ^ 2)) := by unfold dotProduct; fun_prop
  have hmd : Measurable (fun φ => ENNReal.ofReal ((d ⬝ᵥ φ) ^ 2)) := by unfold dotProduct; fun_prop
  have hqa : a ⬝ᵥ (ω⁻¹ • a) = ω⁻¹ * ∑ x, a x ^ 2 := by
    simp [dotProduct, Pi.smul_apply, Finset.mul_sum, pow_two, mul_left_comm]
  have hqd : d ⬝ᵥ (ω⁻¹ • d) = ω⁻¹ * ∑ x, d x ^ 2 := by
    simp [dotProduct, Pi.smul_apply, Finset.mul_sum, pow_two, mul_left_comm]
  unfold sqNorm
  simp_rw [hf]
  rw [lintegral_add_left hma]
  refine (add_le_add (hIR g hg N hN mass a _ ha₀ ha) (hIR g hg N hN mass d _ hd₀ hd)).trans ?_
  rw [hqa, hqd, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, ← Finset.sum_add_distrib]
  have hcoeff (x : TorusSite N) : a x ^ 2 + d x ^ 2 = ((N : ℝ) ^ 4)⁻¹ := by
    simp only [a, d, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, waveCoeff, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_natCast]
    ring
  simp only [hcoeff, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow]
  rw [mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)), mul_one]

end Phi44.Proofs
