module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
public import KPZ.Defs.Plane
public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Foundations.Convexity.LaplaceLogConvex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Planar Gaussian densities and heat averages. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ

open Foundations.HeightHeat

public theorem heatKernel_one_withDensity :
    (volume : Measure Plane).withDensity (fun z => ENNReal.ofReal (heatKernel 1 z)) =
      stdGaussian Plane := by
  have H := (Foundations.split_gaussian_density (0 : Plane) 1 one_ne_zero).symm
  simp only [NNReal.coe_one, Real.sqrt_one, zero_add, one_smul, sub_zero] at H
  exact H.trans Measure.map_id

public theorem heatAverage_scaled {t : ℝ} (ht : 0 < t) (f : Plane → ℝ) (x : Plane) :
    heatAverage t f x = ∫ y, heatKernel 1 y * f (x + Real.sqrt t • y) := by
  let R := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have hR₂ : R ^ 2 = t := Real.sq_sqrt ht.le
  let g (y : Plane) : ℝ := heatKernel t (x - y) * f y
  have he (y : Plane) : g (x + R • y) = t⁻¹ * (heatKernel 1 y * f (x + R • y)) := by
    have H : x - (x + R • y) = -(R • y) := by abel
    simp only [g, H, heatKernel, norm_neg, norm_smul, Real.norm_of_nonneg hR.le, mul_pow, hR₂,
      mul_one]
    rw [show -(t * ‖y‖ ^ 2) / (2 * t) = -‖y‖ ^ 2 / 2 by field_simp]
    rw [mul_inv]
    ring
  have hi := Measure.integral_comp_smul (volume : Measure Plane) (fun y => g (x + y)) R
  change (∫ y : Plane, g (x + R • y)) = _ at hi
  simp_rw [he] at hi
  rw [integral_const_mul, show Module.finrank ℝ Plane = 2 by simp [Plane],
    hR₂, abs_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul] at hi
  have htranslate : (∫ y : Plane, g (x + y)) = heatAverage t f x := by
    simpa only [g, heatAverage, add_comm x] using integral_add_right_eq_self g x
  rw [htranslate] at hi
  exact (mul_left_cancel₀ (inv_ne_zero ht.ne') hi).symm

public theorem contDiff_heatKernel (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (heatKernel τ) := by
  unfold heatKernel
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => Real.exp (-‖x‖ ^ 2 / (2 * τ))) :=
    ((contDiff_norm_sq ℝ).neg.div_const (2 * τ)).exp
  exact contDiff_const.mul hh

private theorem heatKernel_mul_exp_add_sq (x u : Plane) (h : Height) :
    heatKernel 1 (x - u) * Real.exp (h u) * Real.exp (‖x‖ ^ 2 / 2) =
      Real.exp (⟪x, u⟫ + (h u - ‖u‖ ^ 2 / 2 - Real.log (2 * Real.pi))) := by
  unfold heatKernel
  have hc : 0 < 2 * Real.pi := by positivity
  simp only [mul_one, mul_assoc, ← Real.exp_add, norm_sub_sq_real]
  rw [show (2 * Real.pi)⁻¹ = Real.exp (-Real.log (2 * Real.pi)) by
    rw [Real.exp_neg, Real.exp_log hc], ← Real.exp_add]
  congr 1
  ring

public theorem convex_smoothedHeight_add_sq (h : Height) {C : ℝ} (hC : ∀ x, h x ≤ C) :
    ConvexOn ℝ univ fun x : Plane => smoothedHeight 1 h x + ‖x‖ ^ 2 / 2 := by
  let g (x u : Plane) := ⟪x, u⟫ + (h u - ‖u‖ ^ 2 / 2 - Real.log (2 * Real.pi))
  let I (x : Plane) := ∫ u, heatKernel 1 (x - u) * Real.exp (h u)
  have hg (x : Plane) : Measurable (g x) := by
    exact ((continuous_const.inner continuous_id).add
      ((h.continuous.sub ((continuous_id.norm.pow 2).div_const 2)).sub continuous_const)).measurable
  have hc (u : Plane) : ConvexOn ℝ univ fun x => g x u := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    dsimp only [g, smul_eq_mul]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    let c := h u - ‖u‖ ^ 2 / 2 - Real.log (2 * Real.pi)
    change a * ⟪x, u⟫ + b * ⟪y, u⟫ + c ≤ a * (⟪x, u⟫ + c) + b * (⟪y, u⟫ + c)
    linarith only [mul_add a ⟪x, u⟫ c, mul_add b ⟪y, u⟫ c, congrArg (· * c) hab]
  have hI (x : Plane) : 0 < I x :=
    average_pos (by norm_num) h.continuous.measurable hC x
  have hform (x : Plane) :
      (∫⁻ u, ENNReal.ofReal (Real.exp (g x u))) =
        ENNReal.ofReal (I x * Real.exp (‖x‖ ^ 2 / 2)) := by
    have hi := (average_integrable (by norm_num : (0 : ℝ) < 1)
      h.continuous.measurable hC x).mul_const (Real.exp (‖x‖ ^ 2 / 2))
    unfold I
    rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun u => mul_nonneg
        (mul_nonneg (kernel_pos (by norm_num : (0 : ℝ) < 1) (x - u)).le (Real.exp_pos _).le)
        (Real.exp_pos _).le)]
    simp_rw [heatKernel_mul_exp_add_sq]
    rfl
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb₁ : b ≤ 1 := by linarith
  have h := Foundations.laplaceLogConvex Plane Plane volume g hg hc x y b hb hb₁
  rw [show 1 - b = a by linarith, hform, hform, hform] at h
  have hp z : 0 < I z * Real.exp (‖z‖ ^ 2 / 2) := mul_pos (hI z) (Real.exp_pos _)
  rw [ENNReal.ofReal_rpow_of_nonneg (hp x).le ha,
    ENNReal.ofReal_rpow_of_nonneg (hp y).le hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hp x).le a),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (hp x).le _)
      (Real.rpow_nonneg (hp y).le _))] at h
  have hl := Real.log_le_log (hp _) h
  rw [Real.log_mul (Real.rpow_pos_of_pos (hp x) _).ne' (Real.rpow_pos_of_pos (hp y) _).ne',
    Real.log_rpow (hp x), Real.log_rpow (hp y)] at hl
  simp_rw [Real.log_mul (hI _).ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  exact hl

end KPZ
