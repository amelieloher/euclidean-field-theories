module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Complex.Trigonometric
import Phi44.Proofs.S7.Ref.Form

/-!
# Calculus and integrability of the normalized waves

The normalization and the derivatives of the waves are those of
`paper/phi44.tex`, line 2476. The moment input is at lines 2491–2493.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.CoupleLocal

variable {N : ℕ} [NeZero N]

/-- The derivative of the wave in a site direction is its Fourier coefficient. -/
public theorem exports_partialAt_wave (j x : TorusSite N) (φ : TorusField N) :
    partialAt (wave j) x φ = waveCoeff j x := by
  classical
  have h (y : TorusSite N) (_ : y ∈ (Finset.univ : Finset (TorusSite N))) :
      HasFDerivAt (fun ψ : TorusField N => waveCoeff j y * (ψ y : ℂ))
        (waveCoeff j y • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj y))) φ :=
    (Complex.ofRealCLM.hasFDerivAt.comp φ (ContinuousLinearMap.proj y).hasFDerivAt).const_mul _
  unfold partialAt wave
  rw [show (fun ψ : TorusField N => ∑ y, waveCoeff j y * (ψ y : ℂ)) =
      ∑ y, (fun ψ : TorusField N => waveCoeff j y * (ψ y : ℂ)) by
    funext ψ
    rw [Finset.sum_apply], (HasFDerivAt.sum h).fderiv]
  simp [Pi.single_apply, smul_eq_mul, apply_ite Complex.ofReal]

/-- The Fourier character of the wave under translation, with the sign of line 2509. -/
public theorem exports_wave_translate (j y : TorusSite N) (φ : TorusField N) :
    wave j (fun x => φ (x + y)) = Complex.exp (-(wavePhase j y * Complex.I)) * wave j φ := by
  have he (x : TorusSite N) : formWave j (x + y) = formWave j x * formWave j y := by
    simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
  have hc (x : TorusSite N) :
      waveCoeff j x = Complex.exp (-(wavePhase j y * Complex.I)) * waveCoeff j (x + y) := by
    unfold waveCoeff
    change _ = _ * (((N : ℂ) ^ 2)⁻¹ * formWave j (x + y))
    rw [he]
    change _ = _ * (((N : ℂ) ^ 2)⁻¹ *
      (Complex.exp (wavePhase j x * Complex.I) * Complex.exp (wavePhase j y * Complex.I)))
    have hy : Complex.exp (-(wavePhase j y * Complex.I)) *
        Complex.exp (wavePhase j y * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination - ((N : ℂ) ^ 2)⁻¹ * Complex.exp (wavePhase j x * Complex.I) * hy
  conv_lhs =>
    unfold wave
    enter [2, x]
    rw [hc x, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold wave
  exact Equiv.sum_comp (Equiv.addRight y) (fun x => waveCoeff j x * (φ x : ℂ))

end Phi44.Proofs.CoupleLocal
