module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! # Integrating pointwise moments over a finite parameter measure -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.SmoothVersion

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsFiniteMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P]
  {p B : ℝ} {F : X × Ω → ℝ}

private theorem integrable_power (hF : Measurable F)
    (hB : ∀ x, ∫⁻ ω, ENNReal.ofReal (|F (x, ω)| ^ p) ∂P ≤ ENNReal.ofReal (B ^ p)) :
    Integrable (fun x => |F x| ^ p) (ν.prod P) := by
  have hm : Measurable (fun x => |F x| ^ p) := hF.abs.pow_const p
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono hB).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)

/-- A uniform moment of order at least one implies integrability on the product. -/
public theorem integrable_of_uniform_moment (hp : 1 ≤ p) (hF : Measurable F)
    (hB : ∀ x, ∫⁻ ω, ENNReal.ofReal (|F (x, ω)| ^ p) ∂P ≤ ENNReal.ofReal (B ^ p)) :
    Integrable F (ν.prod P) := by
  have hi := integrable_power (ν := ν) hF hB
  refine (hi.add (integrable_const 1)).mono' hF.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖F x‖ ≤ |F x| ^ p + 1
  rw [Real.norm_eq_abs]
  by_cases hx : 1 ≤ |F x|
  · exact (Real.self_le_rpow_of_one_le hx hp).trans (le_add_of_nonneg_right zero_le_one)
  · linarith [Real.rpow_nonneg (abs_nonneg (F x)) p]

/-- Jensen and Tonelli bound the moment of the integral of the absolute value. -/
public theorem integral_abs_moment (hp : 1 ≤ p) (hB₀ : 0 ≤ B) (hF : Measurable F)
    (hB : ∀ x, ∫⁻ ω, ENNReal.ofReal (|F (x, ω)| ^ p) ∂P ≤ ENNReal.ofReal (B ^ p)) :
    ∫⁻ ω, ENNReal.ofReal ((∫ x, |F (x, ω)| ∂ν) ^ p) ∂P ≤
      ENNReal.ofReal ((ν.real univ * B) ^ p) := by
  by_cases hν : ν = 0
  · simp [hν, Real.zero_rpow (by linarith : p ≠ 0)]
  let : NeZero ν := ⟨hν⟩
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hmass : 0 < ν.real univ :=
    ENNReal.toReal_pos (by simpa only [Measure.measure_univ_ne_zero] using hν) (measure_ne_top ν univ)
  have hi := (integrable_of_uniform_moment (ν := ν) hp hF hB).abs.prod_left_ae
  have hip := (integrable_power (ν := ν) hF hB).prod_left_ae
  have hJ : ∀ᵐ ω ∂P, (∫ x, |F (x, ω)| ∂ν) ^ p ≤
      (ν.real univ) ^ (p - 1) * ∫ x, |F (x, ω)| ^ p ∂ν := by
    filter_upwards [hi, hip] with ω hω hωp
    have hj := (convexOn_rpow hp).map_average_le
      ((Real.continuous_rpow_const hp₀).continuousOn) isClosed_Ici
      (Eventually.of_forall fun x => abs_nonneg (F (x, ω))) hω hωp
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr hmass.le)
      (integral_nonneg fun _ => abs_nonneg _), Real.inv_rpow hmass.le] at hj
    have hh := (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hmass p)).1 hj
    have he : ν.real univ ^ p * (ν.real univ)⁻¹ = ν.real univ ^ (p - 1) := by
      rw [Real.rpow_sub hmass, Real.rpow_one, div_eq_mul_inv]
    rwa [← mul_assoc, he] at hh
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((ν.real univ) ^ (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (|F (x, ω)| ^ p) ∂ν ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hJ, hip] with ω hω hωp
      rw [← ofReal_integral_eq_lintegral_ofReal hωp
        (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (F (x, ω))) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hmass.le _)]
      exact ENNReal.ofReal_le_ofReal hω
    _ = ENNReal.ofReal ((ν.real univ) ^ (p - 1)) *
        ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (|F (x, ω)| ^ p) ∂P ∂ν := by
      have hm : Measurable (fun v : Ω × X => ENNReal.ofReal (|F (v.2, v.1)| ^ p)) :=
        (hF.comp measurable_swap).abs.pow_const p |>.ennreal_ofReal
      rw [lintegral_const_mul _ hm.lintegral_prod_right']
      exact congrArg (_ * ·) (lintegral_lintegral_swap
        (hF.abs.pow_const p).ennreal_ofReal.aemeasurable).symm
    _ ≤ ENNReal.ofReal ((ν.real univ) ^ (p - 1)) *
        (ENNReal.ofReal (B ^ p) * ν univ) := by
      gcongr
      exact (lintegral_mono hB).trans_eq (lintegral_const _)
    _ = _ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ)]
      change _ * (_ * ENNReal.ofReal (ν.real univ)) = _
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hmass.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hB₀ _)]
      congr 1
      have he : ν.real univ ^ (p - 1) * ν.real univ = ν.real univ ^ p := by
        calc
          _ = ν.real univ ^ (p - 1) * ν.real univ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hmass, sub_add_cancel]
      rw [he, Real.mul_rpow hmass.le hB₀, mul_comm]

end KPZ.Foundations.SmoothVersion
