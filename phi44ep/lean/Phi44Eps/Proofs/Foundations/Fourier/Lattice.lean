module

public import Phi44Eps.Statements.Foundations.FndA.Torus
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients

/-!
# Fourier analysis on `ℤ³`

Proof of `Phi44Eps.LatticeFourier.Stmt` (paper lines 154, 1101, 2482). The kernel of `F(-Δ)` is the family of the Fourier coefficients of `F(ω₀)`; if it is
summable and `F` is continuous, its Fourier series converges to `F(ω₀)` everywhere; and its quadratic form on functions of finite support is an integral over the
Brillouin zone.
-/

public section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate

namespace Phi44Eps.Proofs.Fourier

/-! ### The symbol of the Laplacian -/

theorem continuous_lapSymbol : Continuous lapSymbol :=
  continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.sub (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ k)))

theorem lapSymbol_nonneg (p : Space) : 0 ≤ lapSymbol p :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))

theorem lapSymbol_neg (p : Space) : lapSymbol (-p) = lapSymbol p := by simp [lapSymbol]

theorem lapSymbol_add_period (p : Space) (z : Site) : lapSymbol (p + (2 * Real.pi) • siteToSpace z) = lapSymbol p := by
  have h (k : Fin 3) : Real.cos ((p + (2 * Real.pi) • siteToSpace z) k) = Real.cos (p k) := by
    have he : (p + (2 * Real.pi) • siteToSpace z) k = p k + (z k : ℝ) * (2 * Real.pi) := by simp [siteToSpace, mul_comm]
    rw [he, Real.cos_add_int_mul_two_pi]
  simp only [lapSymbol, h]

theorem continuous_comp_lapSymbol {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) : Continuous fun p => F (lapSymbol p) :=
  hF.comp_continuous continuous_lapSymbol lapSymbol_nonneg

/-! ### The kernels -/

/-- The kernel of `F(-Δ)` is the family of the Fourier coefficients of `F(ω₀)`: the imaginary part of the integral vanishes, since the symbol is even. -/
theorem laplaceKernel_eq_zoneCoefficient {F : ℝ → ℝ} (hF : IntegrableOn (fun p => F (lapSymbol p)) brillouinZone) (x : Site) :
    (laplaceKernel F x : ℂ) = zoneCoefficient (fun p => (F (lapSymbol p) : ℂ)) x := by
  have hint (z : Site) : IntegrableOn (fun p => (F (lapSymbol p) : ℂ) * Complex.exp ((momentumDot p z : ℂ) * Complex.I)) brillouinZone :=
    (Integrable.ofReal hF).mul_bdd (c := 1) (continuous_exp_momentumDot z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  have hneg : ∫ p in brillouinZone, (F (lapSymbol p) : ℂ) * Complex.exp ((momentumDot p (-x) : ℂ) * Complex.I) =
      ∫ p in brillouinZone, (F (lapSymbol p) : ℂ) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    rw [← setIntegral_brillouinZone_neg]
    simp only [lapSymbol_neg, momentumDot_neg_left, momentumDot_neg_right, neg_neg]
  have hcos : ((∫ p in brillouinZone, F (lapSymbol p) * Real.cos (momentumDot p x) : ℝ) : ℂ) =
      ∫ p in brillouinZone, (F (lapSymbol p) : ℂ) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    have h2 : ∫ p in brillouinZone, (2 : ℂ) * ((F (lapSymbol p) * Real.cos (momentumDot p x) : ℝ) : ℂ) =
        2 * ∫ p in brillouinZone, (F (lapSymbol p) : ℂ) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
      rw [two_mul]
      nth_rewrite 2 [← hneg]
      rw [← integral_add (hint x) (hint (-x))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [momentumDot_neg_right, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg]
      ring
    rw [integral_const_mul, integral_complex_ofReal] at h2
    exact mul_left_cancel₀ two_ne_zero h2
  rw [laplaceKernel, zoneCoefficient, ← hcos]
  push_cast
  rfl

/-- A summable kernel `F(-Δ)` with a continuous function `F` has the symbol `F(ω₀(p))`, at every momentum. -/
theorem latticeFourier_laplaceKernel {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hs : Summable (laplaceKernel F)) (p : Space) :
    latticeFourier (laplaceKernel F) p = (F (lapSymbol p) : ℂ) := by
  have hc := continuous_comp_lapSymbol hF
  obtain ⟨g, hg⟩ := exists_continuous_lift (Complex.continuous_ofReal.comp hc) fun p z => by
    simp only [Function.comp_apply, lapSymbol_add_period]
  have hcoeff (x : Site) : mFourierCoeff g x = (laplaceKernel F (-x) : ℂ) := by
    rw [mFourierCoeff_eq_setIntegral g.continuous.aestronglyMeasurable,
      laplaceKernel_eq_zoneCoefficient (hc.continuousOn.integrableOn_compact isCompact_brillouinZone), zoneCoefficient]
    simp only [hg, Function.comp_apply]
  have hsum : Summable (mFourierCoeff g) := by
    rw [funext hcoeff]
    exact Complex.summable_ofReal.mpr ((Equiv.neg Site).summable_iff.mpr hs)
  have h := hasSum_mFourier_series_apply_of_summable hsum (momentumQuotient p)
  rw [← (Equiv.neg Site).hasSum_iff, hg] at h
  refine (h.congr_fun fun x => ?_).tsum_eq
  simp only [Function.comp_apply, Equiv.neg_apply, hcoeff, neg_neg, mFourier_momentumQuotient, momentumDot_neg_right, Complex.ofReal_neg, smul_eq_mul]

/-- The square of a trigonometric sum with real coefficients. -/
theorem norm_sq_sum_exp (s : Finset Site) (f : Site → ℝ) (p : Space) :
    ‖∑ x ∈ s, (f x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I)‖ ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, f x * f y * Real.cos (momentumDot p (x - y)) := by
  have he (x : Site) : (f x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I) =
      ⟨f x * Real.cos (momentumDot p x), -(f x * Real.sin (momentumDot p x))⟩ := by
    rw [← Complex.ofReal_neg]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  simp_rw [he]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [momentumDot_sub_right, Real.cos_sub]
  ring

/-- The quadratic form of a kernel `F(-Δ)` with an integrable symbol, on functions of finite support. -/
theorem laplaceKernel_quadratic_form {F : ℝ → ℝ} (hF : IntegrableOn (fun p => F (lapSymbol p)) brillouinZone) (s : Finset Site) (f : Site → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, f x * laplaceKernel F (x - y) * f y =
      (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, F (lapSymbol p) * ‖∑ x ∈ s, (f x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I)‖ ^ 2 := by
  have hint (x y : Site) : IntegrableOn (fun p => f x * f y * (F (lapSymbol p) * Real.cos (momentumDot p (x - y)))) brillouinZone :=
    (Integrable.mul_bdd (c := 1) hF (Real.continuous_cos.comp (continuous_momentumDot (x - y))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => Real.abs_cos_le_one _)).const_mul _
  have he (p : Space) : F (lapSymbol p) * ‖∑ x ∈ s, (f x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I)‖ ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, f x * f y * (F (lapSymbol p) * Real.cos (momentumDot p (x - y))) := by
    simp_rw [norm_sq_sum_exp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hint x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, laplaceKernel]
  ring

end Phi44Eps.Proofs.Fourier

namespace Phi44Eps.Proofs

open Phi44Eps.Proofs.Fourier

/-- **Fourier analysis on `ℤ³`** (`Phi44Eps.LatticeFourier.Stmt`). -/
theorem latticeFourier : Phi44Eps.LatticeFourier.Stmt :=
  ⟨fun _ ha => ⟨continuous_latticeFourier ha, zoneCoefficient_latticeFourier ha⟩,
    fun _ _ ha hb => summable_mul_and_plancherel ha hb,
    fun _ _ ha hf x => hasSum_zoneCoefficient_mul ha hf x,
    fun _ hF hs p => latticeFourier_laplaceKernel hF hs p,
    fun _ s f hF => ⟨laplaceKernel_eq_zoneCoefficient hF, laplaceKernel_quadratic_form hF s f⟩⟩

end Phi44Eps.Proofs
