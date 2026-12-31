module

public import KPZ.Proofs.Sec07.Skew.SpectralCoefficient
public import KPZ.Proofs.Sec07.Skew.SpatialModes
import KPZ.Proofs.Sec07.Skew.Cyclic

/-! The time integral for an ordered triple of modes, with the correction
in its first position. This is (7.5) before multiplication by the test factors. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations.LinearField

/-- The rates in this formula are half the squared angular frequencies. -/
@[expose] public noncomputable def pastTripleTime (a b c t r₁ r₂ : ℝ) : ℝ :=
  ∫ s in Iio t, Real.exp (-a * |t-s| - b * |r₁-s| - c * |r₂-s|)

private theorem cosineTransform_neg (η : Mollifier) (k : Plane) :
    cosineTransform η (-k) = cosineTransform η k := by
  simp only [cosineTransform, inner_neg_left, Real.cos_neg]

private theorem covariance_opposite (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    {p : Fin 2 → ℤ} (hp : p ≠ 0) (s r : ℝ) :
    modeCovariance η d l (-p) p s r =
      ((cutoffFactor η d (angularFrequency l p) /
        (l.toReal ^ 2 * ‖angularFrequency l p‖ ^ 2) *
        Real.exp (-(‖angularFrequency l p‖ ^ 2 / 2) * |r-s|) : ℝ) : ℂ) := by
  rw [modeCovariance, ite_eq_left ⟨neg_ne_zero.mpr hp, (neg_neg p).symm⟩,
    frequency_neg, norm_neg, smul_neg, cosineTransform_neg, cutoffFactor, abs_sub_comm s r]
  congr 3
  ring

/-- The past integral in the mixed-mode identity of the Duhamel term, in
real time-kernel form. The case distinction removes all zero modes. -/
public theorem past_mode_integral (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (p q : Fin 2 → ℤ) (t r₁ r₂ : ℝ) :
    let k := angularFrequency l
    (∫ s in Iio t, pastFactor l (-p) (-q) (t-s) 0 *
        (modeCovariance η d l (-p) p s r₁ * modeCovariance η d l (-q) q s r₂)) =
      if p = 0 ∨ q = 0 ∨ p + q = 0 then 0 else
        ((contractedPair η d (k p) (k q) /
          (l.toReal ^ 4 * (‖k p‖ ^ 2 * ‖k q‖ ^ 2)) *
          pastTripleTime (‖k (p+q)‖^2/2) (‖k p‖^2/2) (‖k q‖^2/2) t r₁ r₂ : ℝ) : ℂ) := by
  classical
  let k := angularFrequency l
  let M := contractedPair η d (k p) (k q) / (l.toReal ^ 4 * (‖k p‖ ^ 2 * ‖k q‖ ^ 2))
  let J := pastTripleTime (‖k (p+q)‖^2/2) (‖k p‖^2/2) (‖k q‖^2/2) t r₁ r₂
  change _ = if p = 0 ∨ q = 0 ∨ p + q = 0 then 0 else ((M * J : ℝ) : ℂ)
  by_cases hp : p = 0
  · subst p
    simp only [true_or, ite_true, modeCovariance, neg_zero, ne_eq, not_true_eq_false, false_and,
      ite_false, zero_mul, mul_zero, integral_zero]
  by_cases hq : q = 0
  · subst q
    simp only [true_or, or_true, ite_true, modeCovariance, neg_zero, ne_eq, not_true_eq_false,
      false_and, ite_false, mul_zero, integral_zero]
  by_cases hpq : p + q = 0
  · simp only [hpq, or_true, ite_true, pastFactor, ← neg_add, neg_zero, zero_mul, integral_zero]
  rw [ite_eq_right (not_or.mpr ⟨hp, not_or.mpr ⟨hq, hpq⟩⟩)]
  unfold J pastTripleTime
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iio fun s hs => ?_
  have hst : 0 ≤ t-s := sub_nonneg.mpr (le_of_lt hs)
  rw [covariance_opposite η d l hp, covariance_opposite η d l hq, pastFactor,
    ite_eq_right (by rwa [← neg_add, neg_eq_zero]), ← neg_add, frequency_neg, norm_neg]
  simp only [k, character, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, frequency_neg, inner_neg_left, inner_neg_right, neg_neg, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  unfold M contractedPair k
  rw [abs_of_nonneg hst]
  rw [show -(t-s) * ‖angularFrequency l (p+q)‖^2 / 2 =
    -(‖angularFrequency l (p+q)‖^2/2) * (t-s) by ring]
  simp only [sub_eq_add_neg, Real.exp_add, neg_mul, div_eq_mul_inv, mul_inv_rev, pow_succ]
  ring

/-- If the first position is the radial test, the contribution from its two
time orders is the first-position kernel difference. -/
public theorem pastTripleTime_first_difference {a b c t : ℝ} (ht : 0 ≤ t)
    (habc : 0 < a + (b+c)) :
    pastTripleTime a b c t 0 0 - pastTripleTime a b c 0 t t =
      (2 * (b+c) / (a + (b+c))) * timeKernel a (b+c) t := by
  convert first_position_difference habc ht using 2 <;>
    apply setIntegral_congr_fun measurableSet_Iio <;> intro s hs <;>
    simp only [firstOrder, zero_sub, abs_neg] <;> congr 1 <;> ring

/-- If the correction is in a directional test, its time difference uses the
other-position kernel. The second rate belongs to the radial test here. -/
public theorem pastTripleTime_other_difference {a b c t : ℝ} (ht : 0 ≤ t)
    (habc : 0 < b + (a+c)) :
    pastTripleTime a b c 0 t 0 - pastTripleTime a b c t 0 t =
      -(2 * b / (b + (a+c))) * timeKernel b (a+c) t := by
  convert other_position_difference habc ht using 2 <;>
    apply setIntegral_congr_fun measurableSet_Iio <;> intro s hs <;>
    simp only [firstOrder, zero_sub, abs_neg] <;> congr 1 <;> ring

end KPZ.Skew
