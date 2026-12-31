module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier representation of the continuum heat kernel

The ordinary Fourier convention with frequency (2πp) represents
the heat kernel integrated in paper lines 155 and 206.
-/

open Filter MeasureTheory
open scoped FourierTransform

namespace Phi44.Proofs

/-- The normalized positive-time continuum heat kernel in four dimensions. -/
@[expose] public noncomputable def ouHeatKernel4 (s : ℝ) (x : Space) : ℝ :=
  Real.exp (-(‖x‖ ^ 2 / (4 * s))) / (4 * Real.pi * s) ^ 2

/-- The heat kernel is the inverse Fourier transform of its Gaussian
multiplier. -/
public theorem ou_heat_kernel_inverse_fourier {s : ℝ} (hs : 0 < s) (x : Space) :
    𝓕⁻ (fun p : Space => (Real.exp (-s * ((2 * Real.pi) ^ 2 * ‖p‖ ^ 2)) : ℂ)) x =
      (ouHeatKernel4 s x : ℂ) := by
  let b := s * (2 * Real.pi) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have h := fourier_gaussian_innerProductSpace (V := Space) (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) (-x)
  have he (p : Space) :
      Complex.exp (-(b : ℂ) * (‖p‖ : ℂ) ^ 2) =
        (Real.exp (-s * ((2 * Real.pi) ^ 2 * ‖p‖ ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp only [b]
    push_cast
    ring
  simp_rw [he] at h
  rw [Real.fourierInv_eq_fourier_neg, h, norm_neg, finrank_euclideanSpace_fin]
  unfold ouHeatKernel4
  push_cast
  norm_num only [show (4 : ℂ) / 2 = 2 by norm_num, Complex.cpow_two]
  rw [show -(Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / (b : ℂ) =
    -((‖x‖ : ℂ) ^ 2 / (4 * (s : ℂ))) by
      dsimp only [b]
      push_cast
      field_simp [Real.pi_ne_zero, hs.ne']
      ring]
  have hc : (Real.pi : ℂ) / (b : ℂ) = (4 * (Real.pi : ℂ) * (s : ℂ))⁻¹ := by
    dsimp only [b]
    push_cast
    rw [← one_div]
    field_simp [Real.pi_ne_zero, hs.ne']
    ring
  rw [hc]
  let a := (4 : ℂ) * (Real.pi : ℂ) * (s : ℂ)
  let c := Complex.exp (-((‖x‖ : ℂ) ^ 2 / (4 * (s : ℂ))))
  change a⁻¹ ^ 2 * c = c / a ^ 2
  rw [div_eq_mul_inv, inv_pow, mul_comm]

end Phi44.Proofs
