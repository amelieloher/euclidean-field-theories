module

public import Phi44.Proofs.P1.OU.SamplingInversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real inverse Fourier profiles

The inverse transform of a Hermitian Schwartz function is real.
Multiplication by a real even spectral factor preserves the
Hermitian symmetry of the transform of a real Schwartz test.
-/

open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate

namespace Phi44.Proofs

/-- Fourier transformation conjugates and reverses the frequency under
complex conjugation of the spatial function. -/
public theorem ou_fourier_conj (f : Space → ℂ) (p : Space) :
    𝓕 (fun x => conj (f x)) p = conj (𝓕 f (-p)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [inner_neg_right, mul_neg, smul_eq_mul, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [Complex.ofReal_neg, neg_mul, mul_comm (-(↑_ : ℂ)) Complex.I, mul_neg]
  rw [neg_neg]
  congr 2
  ring

/-- A real Schwartz test has Hermitian Fourier transform. -/
public theorem ou_real_test_fourier_hermitian (h : SchwartzTestFn) (p : Space) :
    (𝓕 (h.postcompCLM Complex.ofRealCLM)) (-p) =
      conj ((𝓕 (h.postcompCLM Complex.ofRealCLM)) p) := by
  simp only [SchwartzMap.fourier_coe]
  change 𝓕 (fun x => (h x : ℂ)) (-p) = conj (𝓕 (fun x => (h x : ℂ)) p)
  simpa only [Complex.conj_ofReal, neg_neg] using (ou_fourier_conj (fun x => (h x : ℂ)) (-p))

/-- The inverse Fourier transform of a Schwartz function with Hermitian
symmetry takes real values. -/
public theorem ou_hermitian_fourier_inv_real (F : SchwartzMap Space ℂ)
    (hF : ∀ p : Space, F (-p) = conj (F p)) (x : Space) :
    ((𝓕⁻ F) x).im = 0 := by
  have he : (fun p : Space => conj (F p)) = fun p => F (-p) := funext fun p => (hF p).symm
  have hc := ou_fourier_conj (F : Space → ℂ) x
  rw [he, ← Real.fourierInv_eq_fourier_comp_neg, ← Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourierInv_coe] at hc
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

/-- Each real-even multiplier of a real test's Fourier transform,
when the product is Schwartz, is the spectrum of a real Schwartz test. -/
public theorem ou_real_schwartz_spectral_profile (h : SchwartzTestFn)
    (m : Space → ℝ) (hm : ∀ p, m (-p) = m p)
    (F : SchwartzMap Space ℂ) (hF : ∀ p, F p = (m p : ℂ) * (𝓕 (h.postcompCLM Complex.ofRealCLM)) p) :
    ∃ v : SchwartzTestFn, ∀ p : Space, (𝓕 (v.postcompCLM Complex.ofRealCLM)) p = F p := by
  let f : SchwartzMap Space ℂ := 𝓕⁻ F
  let v : SchwartzTestFn := f.postcompCLM Complex.reCLM
  have hHerm (p : Space) : F (-p) = conj (F p) := by
    simp only [hF, hm, map_mul, Complex.conj_ofReal, ou_real_test_fourier_hermitian]
  have hEq : v.postcompCLM Complex.ofRealCLM = f := by
    ext x
    change ((f x).re : ℂ) = f x
    exact Complex.ext rfl (ou_hermitian_fourier_inv_real F hHerm x).symm
  exact ⟨v, fun p => by rw [hEq, show f = 𝓕⁻ F from rfl, FourierTransform.fourier_fourierInv_eq]⟩

end Phi44.Proofs
