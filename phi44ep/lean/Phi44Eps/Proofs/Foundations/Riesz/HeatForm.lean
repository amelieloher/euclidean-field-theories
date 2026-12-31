module

public import Phi44Eps.Defs.P1a.Scaling
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The quadratic form of the heat kernel of `ℝ³` in Fourier variables

For `t > 0` and `f, q ∈ C_c(ℝ³)`, `∬ f(x)h_t(x-y)q(y) dx dy = ∫ e^{-4π²t|ξ|²} Re (f̂(ξ) conj (q̂(ξ))) dξ`, where `h_t(x) = (4πt)^{-3/2}e^{-|x|²/(4t)}`.
-/

public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace Phi44Eps.Proofs.Riesz

/-- The product `f̂ conj (q̂)` of two Fourier transforms. -/
@[expose] noncomputable def fourierProd (f q : Space → ℝ) (ξ : Space) : ℂ :=
  𝓕 (fun x => (f x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x => (q x : ℂ)) ξ)

theorem integrable_of_isCc {f : Space → ℝ} (hf : IsCc f) : Integrable f := hf.1.integrable_of_hasCompactSupport hf.2

theorem continuous_fourier {f : Space → ℝ} (hf : IsCc f) : Continuous (𝓕 (fun x => (f x : ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) (integrable_of_isCc hf).ofReal

theorem continuous_fourierProd {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) : Continuous (fourierProd f q) :=
  (continuous_fourier hf).mul (Complex.continuous_conj.comp (continuous_fourier hq))

theorem norm_fourier_le (f : Space → ℝ) (ξ : Space) : ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ≤ ∫ x, ‖f x‖ := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (le_of_eq ?_)
  simp only [Complex.norm_real]

theorem norm_fourierProd_le (f q : Space → ℝ) (ξ : Space) : ‖fourierProd f q ξ‖ ≤ (∫ x, ‖f x‖) * ∫ x, ‖q x‖ := by
  rw [fourierProd, norm_mul, RCLike.norm_conj]
  exact mul_le_mul (norm_fourier_le f ξ) (norm_fourier_le q ξ) (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

/-- The Gaussian is integrable. -/
theorem integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable fun ξ : Space => Real.exp (-(b * ‖ξ‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 0 (0 : Space)).norm
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul]

/-- The heat kernel is the Fourier transform of a Gaussian. -/
private theorem integral_gauss_phase {t : ℝ} (ht : 0 < t) (x : Space) :
    ∫ ξ : Space, ((Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) =
      (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hb : 0 < 4 * Real.pi ^ 2 * t := by positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)) (by rwa [Complex.ofReal_re])
    (-2 * Real.pi * Complex.I) x
  have h1 : ((Real.pi : ℂ) / ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)) ^ (Module.finrank ℝ Space / 2 : ℂ) = (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show Real.pi / (4 * Real.pi ^ 2 * t) = (4 * Real.pi * t)⁻¹ by field_simp, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), Complex.ofReal_cpow (by positivity)]
    congr 1
    simp
  have h2 : (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)) = ((-(‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only []
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The complex form of `integral_heatForm`. -/
private theorem integral_heatForm_complex {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) {t : ℝ} (ht : 0 < t) :
    ∫ z : Space × Space, ((f z.1 * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z.1 - z.2‖ ^ 2 / (4 * t)))) * q z.2 : ℝ) : ℂ) =
      ∫ ξ : Space, ((Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * fourierProd f q ξ := by
  have hp := Real.pi_pos
  have hE := integrable_gauss (b := 4 * Real.pi ^ 2 * t) (by positivity)
  have hK : Integrable (Function.uncurry fun (z : Space × Space) (ξ : Space) =>
      ((f z.1 : ℂ) * (q z.2 : ℂ) * ((Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (((-2 * Real.pi * ⟪z.1 - z.2, ξ⟫ : ℝ) : ℂ) * Complex.I)) := by
    refine Integrable.mul_bdd (c := 1) (((integrable_of_isCc hf).ofReal.mul_prod (integrable_of_isCc hq).ofReal).mul_prod hE.ofReal)
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun p => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hswap := integral_integral_swap hK
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) (hswap.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)))
  · simp only [mul_assoc ((f z.1 : ℂ) * (q z.2 : ℂ))]
    rw [integral_const_mul, integral_gauss_phase ht]
    push_cast
    ring
  · have h1 : ∀ z : Space × Space, ((f z.1 : ℂ) * (q z.2 : ℂ) * ((Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (((-2 * Real.pi * ⟪z.1 - z.2, ξ⟫ : ℝ) : ℂ) * Complex.I) =
        ((Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
          ((Complex.exp (((-2 * Real.pi * ⟪z.1, ξ⟫ : ℝ) : ℂ) * Complex.I) * (f z.1 : ℂ)) *
            starRingEnd ℂ (Complex.exp (((-2 * Real.pi * ⟪z.2, ξ⟫ : ℝ) : ℂ) * Complex.I) * (q z.2 : ℂ))) := by
      intro z
      have h2 : Complex.exp (((-2 * Real.pi * ⟪z.1 - z.2, ξ⟫ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-2 * Real.pi * ⟪z.1, ξ⟫ : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp (((-2 * Real.pi * ⟪z.2, ξ⟫ : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_left]
        congr 1
        push_cast
        ring
      rw [h2, map_mul, Complex.conj_ofReal]
      ring
    simp only [h1]
    rw [integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun x : Space => Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) * (f x : ℂ))
        (fun y : Space => starRingEnd ℂ (Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) * (q y : ℂ))), integral_conj, fourierProd,
      Real.fourier_eq', Real.fourier_eq']
    simp only [smul_eq_mul]

/-- For `t > 0`, `e^{-4π²t|ξ|²} Re (f̂ conj (q̂))` is integrable. -/
theorem integrable_gauss_fourierProd {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) {t : ℝ} (ht : 0 < t) :
    Integrable fun ξ : Space => Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) * (fourierProd f q ξ).re := by
  have hp := Real.pi_pos
  exact (integrable_gauss (b := 4 * Real.pi ^ 2 * t) (by positivity)).mul_bdd (c := (∫ x, ‖f x‖) * ∫ x, ‖q x‖)
    (Complex.continuous_re.comp (continuous_fourierProd hf hq)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => (Complex.abs_re_le_norm _).trans (norm_fourierProd_le f q ξ))

/-- The quadratic form of the heat kernel in Fourier variables. -/
theorem integral_heatForm {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) {t : ℝ} (ht : 0 < t) :
    ∫ z : Space × Space, f z.1 * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z.1 - z.2‖ ^ 2 / (4 * t)))) * q z.2 =
      ∫ ξ : Space, Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) * (fourierProd f q ξ).re := by
  have hp := Real.pi_pos
  have h := congrArg Complex.re (integral_heatForm_complex hf hq ht)
  rw [integral_complex_ofReal, Complex.ofReal_re] at h
  have hi : Integrable fun ξ : Space => ((Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * fourierProd f q ξ :=
    (integrable_gauss (b := 4 * Real.pi ^ 2 * t) (by positivity)).ofReal.mul_bdd (c := (∫ x, ‖f x‖) * ∫ x, ‖q x‖)
      (continuous_fourierProd hf hq).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => norm_fourierProd_le f q ξ)
  rw [h, ← RCLike.re_eq_complex_re, ← integral_re hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]

end Phi44Eps.Proofs.Riesz
