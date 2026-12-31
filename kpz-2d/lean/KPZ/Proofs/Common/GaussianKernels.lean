module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral
public import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-!
# Planar Gaussian kernels

Positive-time kernels have unit mass. Products of two kernels are computed
by completing the square, and Gaussian weights are summable on the integers.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- The product of two heat kernels is a kernel times a shifted Gaussian. -/
theorem heatKernel_mul_sub {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : Plane) :
    heatKernel r y * heatKernel s (y - x) =
      heatKernel (r + s) x * heatKernel (r * s / (r + s)) (y - (r / (r + s)) • x) := by
  have ht : 0 < r + s := add_pos hr hs
  unfold heatKernel
  have hexp : -‖y‖ ^ 2 / (2 * r) + -‖y - x‖ ^ 2 / (2 * s) =
      -‖x‖ ^ 2 / (2 * (r + s)) +
        -‖y - (r / (r + s)) • x‖ ^ 2 / (2 * (r * s / (r + s))) := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change -(y 0 ^ 2 + y 1 ^ 2) / (2 * r) +
      -((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / (2 * s) =
      -(x 0 ^ 2 + x 1 ^ 2) / (2 * (r + s)) +
      -((y 0 - (r / (r + s)) * x 0) ^ 2 + (y 1 - (r / (r + s)) * x 1) ^ 2) /
        (2 * (r * s / (r + s)))
    field_simp
    ring
  calc
    _ = ((2 * Real.pi * r)⁻¹ * (2 * Real.pi * s)⁻¹) *
        (Real.exp (-‖y‖ ^ 2 / (2 * r)) * Real.exp (-‖y - x‖ ^ 2 / (2 * s))) := by ring
    _ = _ := by
      rw [← Real.exp_add, hexp, Real.exp_add]
      field_simp

/-- A Gaussian of positive precision is summable over the integers. -/
theorem summable_int_gaussian {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℤ => Real.exp (-b * (k : ℝ) ^ 2)) := by
  let f : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hb.le))
  have hnat := hanti.summable_of_integrableOn_Ioi_zero
    (integrable_exp_neg_mul_sq hb).integrableOn (fun x _ => (Real.exp_pos _).le)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa only [f, Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

/-- The planar heat kernel has unit mass at positive times. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x : Plane, heatKernel t x = 1 := by
  have he (x : Plane) : heatKernel t x =
      (2 * Real.pi * t)⁻¹ * Real.exp (-((2 * t)⁻¹) * ‖x‖ ^ 2) := by
    rw [heatKernel]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm
    (inv_pos.mpr (mul_pos (by norm_num) ht))]
  have hd : Module.finrank ℝ Plane = 2 := by
    simp only [Plane, finrank_euclideanSpace, Fintype.card_fin]
  rw [hd]
  norm_num only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  field_simp

/-- The planar heat kernel is integrable at positive times. -/
theorem integrable_heatKernel {s : ℝ} (hs : 0 < s) : Integrable (heatKernel s) := by
  let b : ℝ := (2 * s)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (b : ℂ).re from hb) 0 (0 : Plane)).re
  have hr : Integrable (fun x : Plane => Real.exp (-b * ‖x‖ ^ 2)) := by
    simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, RCLike.re_eq_complex_re, Complex.exp_ofReal_re] using hg
  have he (x : Plane) : heatKernel s x = (2 * Real.pi * s)⁻¹ * Real.exp (-b * ‖x‖ ^ 2) := by
    rw [heatKernel]
    congr 2
    dsimp only [b]
    ring
  change Integrable (fun x => heatKernel s x)
  simp_rw [he]
  exact hr.const_mul _

/-- Translating the heat kernel preserves its mass. -/
theorem lintegral_heatKernel_sub_right {t : ℝ} (ht : 0 < t) (m : Plane) :
    (∫⁻ y : Plane, ENNReal.ofReal (heatKernel t (y - m))) = 1 := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    ((measurePreserving_add_right volume (-m)).lintegral_comp
      (f := fun y : Plane => ENNReal.ofReal (heatKernel t y))
      (by unfold heatKernel; fun_prop)).trans (resolvent_lintegral_heatKernel ht)

/-- The reflected and translated heat kernel has unit mass. -/
theorem lintegral_heatKernel_sub_left {t : ℝ} (ht : 0 < t) (y : Plane) :
    (∫⁻ x, ENNReal.ofReal (heatKernel t (y - x))) = 1 := by
  have he (x : Plane) : heatKernel t (y - x) = heatKernel t (x - y) := by
    rw [heatKernel, heatKernel, norm_sub_rev]
  simp_rw [he, sub_eq_add_neg]
  exact (lintegral_add_right_eq_self (fun x => ENNReal.ofReal (heatKernel t x)) (-y)).trans
    (resolvent_lintegral_heatKernel ht)

/-- Increasing the heat time by a factor of two gives this Gaussian ratio. -/
theorem heatKernel_double_time {t : ℝ} (ht : 0 < t) (x : Plane) :
    heatKernel t x = 2 * heatKernel (2 * t) x * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  have hpi := Real.pi_ne_zero
  unfold heatKernel
  rw [← mul_assoc, ← mul_assoc, mul_assoc (2 * _), ← Real.exp_add]
  congr 1
  · field_simp
  · congr 1
    ring

/-- The heat kernel is even in its spatial argument. -/
theorem heatKernel_sub_swap (s : ℝ) (x y : Plane) :
    heatKernel s (x - y) = heatKernel s (y - x) := by
  unfold heatKernel
  rw [← norm_neg (x - y), neg_sub]

/-- The reflected and translated heat kernel is measurable. -/
theorem measurable_heatKernel_sub_left (t : ℝ) (y : Plane) :
    Measurable (fun x : Plane => heatKernel t (y - x)) :=
  resolvent_measurable_heatKernel.comp (measurable_const.prodMk (measurable_const.sub
    measurable_id))

/-- The nonnegative-valued heat kernel is measurable. -/
theorem measurable_ofReal_heatKernel (s : ℝ) :
    Measurable (fun x : Plane => ENNReal.ofReal (heatKernel s x)) :=
  ENNReal.measurable_ofReal.comp
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id))

/-- The logarithm of the planar kernel is a constant minus a quadratic term. -/
theorem log_heatKernel {t : ℝ} (ht : 0 < t) (x : Plane) :
    Real.log (heatKernel t x) = -Real.log (2 * Real.pi * t) - ‖x‖ ^ 2 / (2 * t) := by
  rw [heatKernel, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  ring

/-- The logarithm of the planar kernel with its inverse normalization. -/
theorem log_heatKernel_inv {T : ℝ} (hT : 0 < T) (z : Plane) :
    Real.log (heatKernel T z) = Real.log (2 * Real.pi * T)⁻¹ - ‖z‖ ^ 2 / (2 * T) := by
  have hc : 0 < (2 * Real.pi * T)⁻¹ := by positivity
  rw [heatKernel, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end KPZ
