module

public import YMFlow.M3.Proofs.Kernels.ClInf2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# l.kernels, helper: Gaussian integrals on `ℝ⁴`

`∫ e^{-s|k|²}e^{ik·x} dk = (π/s)²e^{-|x|²/(4s)}` (Mathlib's `integral_cexp_neg_mul_sum_add`), the integrability of the
Gaussians, and the Schwinger representation `e^{-a}a⁻¹ = ∫_1^∞ e^{-sa} ds`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex Filter Topology

namespace YMFlow.M3.Proofs.Kernels

/-- `e^{ik·x}`. -/
def ek (x k : Dir → ℝ) : ℂ := Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ))

lemma norm_ek (x k : Dir → ℝ) : ‖ek x k‖ = 1 := by
  rw [ek, Complex.norm_exp]
  simp

lemma continuous_ek (x : Dir → ℝ) : Continuous (ek x) := by
  unfold ek M3.Extension.kdot
  fun_prop

lemma gauss_integrand (s : ℝ) (x k : Dir → ℝ) :
    ((Real.exp (-(s * esq k)) : ℝ) : ℂ) * ek x k =
      Complex.exp (-(s : ℂ) * ∑ i, (k i : ℂ) ^ 2 + ∑ i, (Complex.I * x i) * k i) := by
  rw [ek, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [esq, M3.Extension.kdot]
  push_cast
  congr 1
  · ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Fourier transform of a Gaussian on `ℝ⁴`.** -/
theorem gauss_ft {s : ℝ} (hs : 0 < s) (x : Dir → ℝ) :
    ∫ k, ((Real.exp (-(s * esq k)) : ℝ) : ℂ) * ek x k =
      (((π / s) ^ 2 * Real.exp (-(esq x / (4 * s))) : ℝ) : ℂ) := by
  simp_rw [gauss_integrand]
  have hb : 0 < (s : ℂ).re := by simpa using hs
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb]
  have hc : (Fintype.card Dir : ℂ) / 2 = ((2 : ℕ) : ℂ) := by simp; norm_num
  rw [hc, Complex.cpow_natCast]
  have e1 : (∑ i : Dir, (Complex.I * (x i : ℂ)) ^ 2) = -((esq x : ℝ) : ℂ) := by
    simp only [esq]; push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Complex.I_sq]; ring
  rw [e1]
  push_cast
  congr 2
  ring

lemma integrable_gauss {s : ℝ} (hs : 0 < s) (x : Dir → ℝ) :
    Integrable fun k => ((Real.exp (-(s * esq k)) : ℝ) : ℂ) * ek x k := by
  simp_rw [gauss_integrand]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add (by simpa using hs) _

lemma integrable_rgauss {s : ℝ} (hs : 0 < s) : Integrable fun k : Dir → ℝ => Real.exp (-(s * esq k)) := by
  have h := (integrable_gauss hs 0).norm
  refine h.congr (ae_of_all _ fun k => ?_)
  simp only [norm_mul, norm_ek, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma integral_rgauss {s : ℝ} (hs : 0 < s) : ∫ k : Dir → ℝ, Real.exp (-(s * esq k)) = (π / s) ^ 2 := by
  have h := gauss_ft hs 0
  have h0 : esq (0 : Dir → ℝ) = 0 := by simp [esq]
  simp only [h0, zero_div, neg_zero, Real.exp_zero, mul_one] at h
  have e : ∀ k, ek 0 k = 1 := fun k => by simp [ek, M3.Extension.kdot]
  simp only [e, mul_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Schwinger**: `e^{-a}a⁻¹ = ∫_1^∞ e^{-sa} ds`. -/
lemma schwinger1 {a : ℝ} (ha : 0 < a) : ∫ s in Ioi (1 : ℝ), Real.exp (-(s * a)) = Real.exp (-a) * a⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) 1
  simp_rw [show ∀ s : ℝ, -(s * a) = -a * s from fun s => by ring]
  rw [h]; field_simp

end YMFlow.M3.Proofs.Kernels
