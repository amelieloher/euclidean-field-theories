module

public import Phi44Eps.Statements.Foundations.FndA.Torus
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus

/-!
# Fourier series of summable functions on `ℤ³`

The Fourier transform `â` of `a ∈ ℓ¹(ℤ³)` is continuous and periodic, its coefficients are `a`, and the coefficients of `âf` are the convolution of `a` with those
of the integrable function `f`: Fubini for the sum over the sites, since `∑|a(y)| ∫|f| < ∞`. Paper lines 154, 1101, 2482.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Phi44Eps.Proofs.Fourier

theorem continuous_momentumDot (x : Site) : Continuous fun p : Space => momentumDot p x :=
  continuous_finsetSum _ fun k _ => (PiLp.continuous_apply 2 _ k).mul_const _

theorem momentumDot_neg_right (p : Space) (x : Site) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]

theorem momentumDot_neg_left (p : Space) (x : Site) : momentumDot (-p) x = -momentumDot p x := by simp [momentumDot]

theorem momentumDot_sub_right (p : Space) (x y : Site) : momentumDot p (x - y) = momentumDot p x - momentumDot p y := by
  simp [momentumDot, mul_sub]

theorem momentumDot_zero_right (p : Space) : momentumDot p 0 = 0 := by simp [momentumDot]

theorem norm_exp_neg_momentumDot (p : Space) (x : Site) : ‖Complex.exp (-(momentumDot p x : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_exp_momentumDot (x : Site) : Continuous fun p : Space => Complex.exp ((momentumDot p x : ℂ) * Complex.I) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_momentumDot x)).mul_const _)

theorem continuous_exp_neg_momentumDot (x : Site) : Continuous fun p : Space => Complex.exp (-(momentumDot p x : ℂ) * Complex.I) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_momentumDot x)).neg.mul_const _)

/-- The Fourier series of a summable function converges absolutely. -/
theorem summable_latticeFourier {a : Site → ℝ} (ha : Summable a) (p : Space) :
    Summable fun x => (a x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_exp_neg_momentumDot, mul_one, Complex.norm_real] using ha.norm

theorem continuous_latticeFourier {a : Site → ℝ} (ha : Summable a) : Continuous (latticeFourier a) := by
  refine continuous_tsum (fun x => continuous_const.mul (continuous_exp_neg_momentumDot x)) ha.norm fun x p => ?_
  rw [norm_mul, norm_exp_neg_momentumDot, mul_one, Complex.norm_real]

/-- The coefficients of `âf` are the convolution of `a ∈ ℓ¹` with the coefficients of the integrable function `f`. -/
theorem hasSum_zoneCoefficient_mul {a : Site → ℝ} {f : Space → ℂ} (ha : Summable a) (hf : IntegrableOn f brillouinZone) (x : Site) :
    HasSum (fun y => (a (x - y) : ℂ) * zoneCoefficient f y) (zoneCoefficient (fun p => latticeFourier a p * f p) x) := by
  let T : Site → Space → ℂ := fun z p => (a z : ℂ) * (f p * Complex.exp ((momentumDot p (x - z) : ℂ) * Complex.I))
  have hint (z : Site) : IntegrableOn (fun p => f p * Complex.exp ((momentumDot p z : ℂ) * Complex.I)) brillouinZone :=
    hf.mul_bdd (c := 1) (continuous_exp_momentumDot z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  have hT (z : Site) : IntegrableOn (T z) brillouinZone := (hint (x - z)).const_mul _
  have hnorm (z : Site) : ∫ p in brillouinZone, ‖T z p‖ = |a z| * ∫ p in brillouinZone, ‖f p‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [T, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsum := hasSum_integral_of_summable_integral_norm hT (by simp_rw [hnorm]; exact ha.abs.mul_right _)
  have hlim (p : Space) : ∑' z, T z p = latticeFourier a p * f p * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    rw [latticeFourier, mul_assoc, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    have he : Complex.exp ((momentumDot p (x - z) : ℂ) * Complex.I) =
        Complex.exp (-(momentumDot p z : ℂ) * Complex.I) * Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, momentumDot_sub_right]
      congr 1
      push_cast
      ring
    simp only [T, he]
    ring
  simp_rw [hlim] at hsum
  have h := (hsum.mul_left (((2 * Real.pi : ℂ)⁻¹) ^ 3))
  rw [← (Equiv.subLeft x).hasSum_iff] at h
  refine h.congr_fun fun y => ?_
  simp only [Function.comp_apply, Equiv.subLeft_apply, T, sub_sub_cancel, zoneCoefficient]
  rw [integral_const_mul]
  ring

/-- The coefficients of the constant function `1`. -/
theorem zoneCoefficient_one (x : Site) : zoneCoefficient (fun _ => 1) x = if x = 0 then 1 else 0 := by
  simp only [zoneCoefficient, one_mul, setIntegral_brillouinZone_exp]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs
  · field_simp
  · simp

/-- The coefficients of `â` are `a`. -/
theorem zoneCoefficient_latticeFourier {a : Site → ℝ} (ha : Summable a) (x : Site) : zoneCoefficient (latticeFourier a) x = (a x : ℂ) := by
  have h := hasSum_zoneCoefficient_mul ha (f := fun _ => 1) (integrableOn_const isCompact_brillouinZone.measure_lt_top.ne) x
  simp only [zoneCoefficient_one, mul_one] at h
  have h' := hasSum_ite_eq (0 : Site) (a x : ℂ)
  refine h.unique (h'.congr_fun fun y => ?_)
  by_cases hy : y = 0 <;> simp [hy]

/-- The coefficients of the complex conjugate. -/
theorem zoneCoefficient_conj (f : Space → ℂ) (x : Site) : zoneCoefficient (fun p => conj (f p)) x = conj (zoneCoefficient f (-x)) := by
  rw [zoneCoefficient, zoneCoefficient, map_mul, ← integral_conj]
  congr 1
  · rw [map_pow, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, momentumDot_neg_right, Complex.ofReal_neg, map_neg, neg_mul_neg]

/-- Plancherel's formula for two summable functions. -/
theorem summable_mul_and_plancherel {a b : Site → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (fun x => a x * b x) ∧ ((∑' x, a x * b x : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ)⁻¹) ^ 3 * ∫ p in brillouinZone, latticeFourier a p * conj (latticeFourier b p) := by
  have hc : Continuous fun p => conj (latticeFourier b p) := Complex.continuous_conj.comp (continuous_latticeFourier hb)
  have h := hasSum_zoneCoefficient_mul ha (hc.continuousOn.integrableOn_compact isCompact_brillouinZone) 0
  simp only [zoneCoefficient_conj, zoneCoefficient_latticeFourier hb, Complex.conj_ofReal, zero_sub] at h
  rw [← (Equiv.neg Site).hasSum_iff] at h
  have h' : HasSum (fun x => ((a x * b x : ℝ) : ℂ)) (zoneCoefficient (fun p => latticeFourier a p * conj (latticeFourier b p)) 0) := by
    refine h.congr_fun fun x => ?_
    simp
  refine ⟨Complex.summable_ofReal.mp h'.summable, ?_⟩
  rw [Complex.ofReal_tsum, h'.tsum_eq, zoneCoefficient]
  simp only [momentumDot_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

end Phi44Eps.Proofs.Fourier
