module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.Analysis.Complex.Basic
import Phi44.Proofs.S9.Flow.GibbsParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite-coordinate Fourier tests of the score

For the integration by parts in paper line 2942 the test can be a
plane wave in the field variables. Its derivative is a constant
multiple of the same plane wave.
-/

open MeasureTheory

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Fourier pairing of the score equals the characteristic-function
value times the coefficient of the differentiated coordinate. -/
public theorem criticalFlow_gibbsFourierParts {H : (X → ℝ) → ℝ}
    (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H)
    (i : X) (hSi : Integrable (sitePartial i H) (gibbsLaw H)) (a : X → ℝ) :
    (∫ z, (sitePartial i H z : ℂ) * Complex.exp ((↑(∑ j, a j * z j) : ℂ) * Complex.I)
      ∂gibbsLaw H) =
      ((a i : ℂ) * Complex.I) * ∫ z, Complex.exp ((↑(∑ j, a j * z j) : ℂ) * Complex.I)
        ∂gibbsLaw H := by
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ j, a j • ContinuousLinearMap.proj j
  have hL (z : X → ℝ) : L z = ∑ j, a j * z j := by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hunit : L (Pi.single i 1) = a i := by
    rw [hL]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  let ρ := gibbsLaw H
  let : IsProbabilityMeasure ρ := hμ.isProbabilityMeasure
  let S := sitePartial i H
  let P (z : X → ℝ) := Complex.exp ((L z : ℂ) * Complex.I)
  let c (z : X → ℝ) := Real.cos (L z)
  let s (z : X → ℝ) := Real.sin (L z)
  have hc : Differentiable ℝ c := Real.differentiable_cos.comp L.differentiable
  have hs : Differentiable ℝ s := Real.differentiable_sin.comp L.differentiable
  have hc' : sitePartial i c = fun z => -a i * s z := by
    funext z
    rw [sitePartial, L.hasFDerivAt.cos.fderiv, smul_apply, smul_eq_mul, hunit]
    dsimp only [s]
    ring
  have hs' : sitePartial i s = fun z => a i * c z := by
    funext z
    rw [sitePartial, L.hasFDerivAt.sin.fderiv, smul_apply, smul_eq_mul, hunit]
    dsimp only [c]
    ring
  have hp (z : X → ℝ) : P z = (c z : ℂ) + (s z : ℂ) * Complex.I := by
    simp only [P, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, c, s]
  have hpc (z : X → ℝ) : (P z).re = c z := by
    rw [hp]
    simp
  have hps (z : X → ℝ) : (P z).im = s z := by
    rw [hp]
    simp
  have hBound (F : (X → ℝ) → ℝ) (hF : Continuous F) (hF1 : ∀ z, |F z| ≤ 1) :
      Integrable F ρ ∧ Integrable (fun z => S z * F z) ρ := by
    refine ⟨(integrable_const 1).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hF1 z)), ?_⟩
    refine hSi.norm.mono' (hSi.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_eq_abs (F z)]
      exact (mul_le_mul_of_nonneg_left (hF1 z) (norm_nonneg (S z))).trans_eq (mul_one _)
  have hci := hBound c hc.continuous fun z => Real.abs_cos_le_one (L z)
  have hsi := hBound s hs.continuous fun z => Real.abs_sin_le_one (L z)
  have hcos := criticalFlow_gibbsParts i hH hμ hc hci.1
    (by rw [hc']; exact hsi.1.const_mul _) hci.2
  have hsin := criticalFlow_gibbsParts i hH hμ hs hsi.1
    (by rw [hs']; exact hci.1.const_mul _) hsi.2
  rw [hc', integral_const_mul] at hcos
  rw [hs', integral_const_mul] at hsin
  have hcP : Continuous P := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  have hnP (z : X → ℝ) : ‖P z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hpInt : Integrable P ρ := (integrable_const (1 : ℝ)).mono'
    hcP.aestronglyMeasurable (ae_of_all _ fun z => (hnP z).le)
  have hsPInt : Integrable (fun z => (S z : ℂ) * P z) ρ := by
    refine hSi.norm.mono' (hSi.ofReal.aestronglyMeasurable.mul hcP.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by rw [norm_mul, hnP, mul_one, Complex.norm_real]
  simp_rw [← hL]
  change (∫ z, (S z : ℂ) * P z ∂ρ) = _ * (∫ z, P z ∂ρ)
  have hrw (z : X → ℝ) : ((S z : ℂ) * P z).re = S z * c z := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hpc]
  have hiw (z : X → ℝ) : ((S z : ℂ) * P z).im = S z * s z := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hps]
  have hRe (G : (X → ℝ) → ℂ) (hG : Integrable G ρ) :
      (∫ z, G z ∂ρ).re = ∫ z, (G z).re ∂ρ := (integral_re hG).symm
  have hIm (G : (X → ℝ) → ℂ) (hG : Integrable G ρ) :
      (∫ z, G z ∂ρ).im = ∫ z, (G z).im ∂ρ := (integral_im hG).symm
  apply Complex.ext
  · rw [hRe _ hsPInt, Complex.mul_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      hIm _ hpInt]
    simp only [zero_mul, sub_zero, add_zero, mul_one, hrw, hps]
    linarith only [hcos]
  · rw [hIm _ hsPInt, Complex.mul_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      hRe _ hpInt]
    simp only [zero_mul, sub_zero, add_zero, zero_add, mul_one, hiw, hpc]
    exact hsin.symm

end Phi44.Proofs
