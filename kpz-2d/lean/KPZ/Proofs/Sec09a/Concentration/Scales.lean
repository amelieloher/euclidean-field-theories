module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Scales and error terms in the concentration proof

Bounds for the constants in the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory

namespace KPZ

private theorem exp_ge_sq_quarter {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have he : t / 2 ≤ Real.exp (t / 2) := by linarith only [Real.add_one_le_exp (t / 2)]
  have he' := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) he 2
  rw [pow_two (Real.exp (t / 2)), ← Real.exp_add, add_halves] at he'
  simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using he'

theorem concentration_exit_error {C c α : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hα : 0 ≤ α) (hαC : 8 * C ≤ α) (hαc : 32 / c ≤ α) :
    C * Real.exp (-c * Real.exp (α / 2)) ≤ Real.exp (-α) / 8 := by
  have he : 2 * α ≤ c * Real.exp (α / 2) := by
    have hcα := (div_le_iff₀ hc).mp hαc
    have hh := mul_le_mul_of_nonneg_left (exp_ge_sq_quarter (show 0 ≤ α / 2 by positivity)) hc.le
    nlinarith only [hh, mul_le_mul_of_nonneg_right hcα hα]
  have hC' : C * Real.exp (-α) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [Real.add_one_le_exp α, hαC]
  calc
    _ ≤ C * Real.exp (-2 * α) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) hC.le
    _ = (C * Real.exp (-α)) * Real.exp (-α) := by
      rw [show -2 * α = -α + -α by ring, Real.exp_add, mul_assoc]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hC' (Real.exp_pos (-α)).le]

theorem concentration_failure_error {α : ℝ} (hα : 16 ≤ α) :
    Real.sqrt (Real.exp (-(1 / (4 * Real.exp (-α))))) ≤ Real.exp (-(α / 2)) := by
  have hα0 : 0 ≤ α := by linarith
  have he : 4 * α ≤ Real.exp α := by
    nlinarith only [exp_ge_sq_quarter hα0,
      mul_le_mul_of_nonneg_right hα hα0]
  have ht : 1 / (4 * Real.exp (-α)) = Real.exp α / 4 := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [ht, ← Real.exp_half]
  exact Real.exp_le_exp.mpr (by linarith only [he])

theorem concentration_radius_error {s u α L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hu : s * Real.exp (3 * α) ≤ u) :
    (11 * Real.sqrt (Real.exp (α / 2) * s * L) / Real.exp (-α)) ^ 2 / u ≤
      121 * L * Real.exp (-(α / 2)) := by
  have hu0 : 0 < u := (mul_pos hs (Real.exp_pos _)).trans_le hu
  rw [(show (11 * Real.sqrt (Real.exp (α / 2) * s * L) / Real.exp (-α)) ^ 2 =
    121 * (Real.exp (α / 2) * s * L) / Real.exp (-α) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num)]
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hs (Real.exp_pos _)) hu).trans_eq ?_
  rw [Real.exp_neg, inv_pow, div_inv_eq_mul, ← Real.exp_nat_mul]
  have hr : Real.exp (3 * α) = Real.exp (α / 2) * Real.exp (2 * α) * Real.exp (α / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hr, Real.exp_neg]
  push_cast
  field_simp [hs.ne', Real.exp_ne_zero]

theorem concentration_entropy_error {s u α a : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hU : u ≤ 2 * (s * Real.exp (3 * α))) :
    -4 * α - a - (1 / 2 + Real.log 512) ≤
      Real.log ((Real.exp (-α) / 4 * (Real.pi * s / 4) ^ 2) *
        (Real.exp (-(a + 1 / 2)) / ((2 * Real.pi) ^ 2 * (u * s)))) := by
  have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp (-α) * s)
    hu hU
  have h₀ : Real.exp (-α) * s / (2 * (s * Real.exp (3 * α))) =
      Real.exp (-4 * α) / 2 := by
    rw [show -4 * α = -α - 3 * α by ring, Real.exp_sub]
    field_simp [hs.ne', Real.exp_ne_zero]
  rw [h₀] at h
  have h₁ : (Real.exp (-α) / 4 * (Real.pi * s / 4) ^ 2) *
        (Real.exp (-(a + 1 / 2)) / ((2 * Real.pi) ^ 2 * (u * s))) =
      (Real.exp (-α) * s / u) * (Real.exp (-(a + 1 / 2)) / 256) := by
    field_simp [hs.ne', hu.ne', Real.pi_ne_zero]
    ring
  rw [h₁]
  have he :
      Real.log (Real.exp (-4 * α) / 2 * (Real.exp (-(a + 1 / 2)) / 256)) =
        -4 * α - a - (1 / 2 + Real.log 512) := by
    rw [show Real.exp (-4 * α) / 2 * (Real.exp (-(a + 1 / 2)) / 256) =
        Real.exp (-4 * α + -(a + 1 / 2)) / 512 by rw [Real.exp_add]; ring,
      Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
    ring
  rw [← he]
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right h (by positivity))

theorem concentration_shifted_square {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (h : ℝ) :
    (∫ ω, (Y ω - h) ^ 2 ∂P) =
      variance Y P + ((∫ ω, Y ω ∂P) - h) ^ 2 := by
  have hZ : MemLp (fun ω => Y ω - h) 2 P := hY.sub (memLp_const h)
  have he := variance_eq_sub hZ
  change variance (fun ω => Y ω - h) P =
    (∫ ω, (Y ω - h) ^ 2 ∂P) - (∫ ω, Y ω - h ∂P) ^ 2 at he
  rw [variance_sub_const hY.aestronglyMeasurable h,
    integral_sub (hY.integrable (by norm_num)) (integrable_const h),
    integral_const, probReal_univ, one_smul] at he
  linarith only [he]

end KPZ
