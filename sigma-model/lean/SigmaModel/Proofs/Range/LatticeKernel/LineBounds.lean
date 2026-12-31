module

public import SigmaModel.Statements.Range.Bonds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite line kernel estimates for RelaxBondLatticeLimit, P2:L6434–6437
-/

public section

namespace SigmaModel.RelaxBondLatticeLimit

open MeasureTheory Set Real intervalIntegral

noncomputable section

private def gap (x : ℝ) := 1 - cos x

private def weight (t x : ℝ) := exp (-2 * t * gap x)

private theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := sub_nonneg.mpr (cos_le_one x)

private theorem gap_le (x : ℝ) : gap x ≤ 2 := by
  unfold gap
  linarith [neg_one_le_cos x]

private theorem interval_order : -π < π := by linarith [pi_pos]

private theorem continuous_weight (t : ℝ) : Continuous (weight t) := by
  unfold weight gap
  fun_prop

private theorem line_one (t : ℝ) :
    relaxBondLineHeat t 1 = (∫ x in -π..π, weight t x * cos x) / (2 * π) := by
  simp [relaxBondLineHeat, weight, gap]

private theorem line_diff (t : ℝ) :
    relaxBondLineHeat t 0 - relaxBondLineHeat t 1 =
      (∫ x in -π..π, weight t x * gap x) / (2 * π) := by
  rw [line_one]
  simp only [relaxBondLineHeat, Int.cast_zero, zero_mul, cos_zero, mul_one,
    ← sub_div]
  change ((∫ x in -π..π, weight t x) -
    (∫ x in -π..π, weight t x * cos x)) / _ = _
  rw [← intervalIntegral.integral_sub (f := weight t) (g := fun x => weight t x * cos x)
    ((continuous_weight t).intervalIntegrable _ _)
    ((continuous_weight t).mul continuous_cos |>.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold gap
  ring

private theorem line_one_ibp (t : ℝ) :
    (∫ x in -π..π, weight t x * cos x) =
      2 * t * ∫ x in -π..π, weight t x * sin x ^ 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => weight t y * sin y)
      (weight t x * cos x - 2 * t * (weight t x * sin x ^ 2)) x := by
    unfold weight gap
    have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).const_mul
      (-2 * t)).exp.mul (hasDerivAt_sin x)
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun x _ => hd x) (by unfold weight gap; exact Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [sin_pi, sin_neg, neg_zero, mul_zero, sub_self] at h
  rw [intervalIntegral.integral_sub (f := fun x => weight t x * cos x)
    (g := fun x => 2 * t * (weight t x * sin x ^ 2))
    ((continuous_weight t).mul continuous_cos |>.intervalIntegrable _ _)
    (by unfold weight gap; exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul] at h
  linarith

private theorem line_one_pos {t : ℝ} (ht : 0 < t) : 0 < relaxBondLineHeat t 1 := by
  rw [line_one, line_one_ibp]
  refine div_pos (mul_pos (by positivity) ?_) (by positivity)
  apply intervalIntegral.integral_pos interval_order
  · unfold weight gap
    fun_prop
  · intro x _
    unfold weight
    positivity
  · refine ⟨π / 2, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    rw [sin_pi_div_two]
    unfold weight
    positivity

private theorem line_diff_pos (t : ℝ) :
    0 < relaxBondLineHeat t 0 - relaxBondLineHeat t 1 := by
  rw [line_diff]
  refine div_pos ?_ (by positivity)
  apply intervalIntegral.integral_pos interval_order
  · unfold weight gap
    fun_prop
  · intro x _
    unfold weight
    exact mul_nonneg (exp_pos _).le (gap_nonneg x)
  · refine ⟨π / 2, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    simp [weight, gap, cos_pi_div_two, exp_pos]

private theorem gap_lower {x : ℝ} (hx : x ∈ Icc (-π) π) :
    2 / π ^ 2 * x ^ 2 ≤ gap x := by
  have ha : |x / 2| ≤ π / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (abs_le.mpr hx) (by norm_num)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / π * |x / 2|)
    (mul_abs_le_abs_sin ha) 2
  rw [mul_pow, sq_abs, sq_abs, div_pow] at h
  unfold gap
  rw [show cos x = 1 - 2 * sin (x / 2) ^ 2 by
    convert cos_two_mul_eq_one_sub (x / 2) using 2; ring]
  have he : 2 ^ 2 / π ^ 2 * (x / 2) ^ 2 = x ^ 2 / π ^ 2 := by ring
  rw [he] at h
  linarith only [h, show 2 / π ^ 2 * x ^ 2 = 2 * (x ^ 2 / π ^ 2) by ring]

private def gaussian (t x : ℝ) := exp (-(2 / π ^ 2 * (1 + t)) * x ^ 2)

private theorem weight_bound {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (-π) π) :
    weight t x ≤ exp 4 * gaussian t x := by
  rw [weight, gaussian, ← exp_add]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (gap_lower hx) (show 0 ≤ 1 + t by linarith)
  have h' := mul_nonneg ht (gap_nonneg x)
  nlinarith only [h, h', gap_le x]

private theorem weight_gap_bound {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (-π) π) :
    (1 + t) * (weight t x * gap x) ≤ exp 4 * gaussian t x := by
  let u := (1 + t) * gap x
  have h : u ≤ exp u := by linarith [add_one_le_exp u]
  have he : exp (2 * gap x - u) ≤ exp 4 * gaussian t x := by
    rw [gaussian, ← exp_add]
    apply exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (gap_lower hx) (show 0 ≤ 1 + t by linarith)
    dsimp [u]
    nlinarith only [h₁, gap_le x]
  calc
    _ = exp (-2 * t * gap x) * u := by unfold weight u; ring
    _ ≤ exp (-2 * t * gap x) * exp u := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = exp (2 * gap x - u) := by rw [← exp_add]; congr 1; dsimp [u]; ring
    _ ≤ _ := he

private theorem gaussian_integral_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in -π..π, gaussian t x) ≤ √(π / (2 / π ^ 2 * (1 + t))) := by
  rw [intervalIntegral.integral_of_le interval_order.le, ← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
    (Filter.Eventually.of_forall fun _ => exp_pos _ |>.le)

private theorem line_bounds {t : ℝ} (ht : 0 ≤ t) :
    let B := exp 4 * √(π / (2 / π ^ 2 * (1 + t))) / (2 * π)
    relaxBondLineHeat t 1 ≤ B ∧
      (1 + t) * (relaxBondLineHeat t 0 - relaxBondLineHeat t 1) ≤ B := by
  dsimp only
  have hg : Continuous (gaussian t) := by unfold gaussian; fun_prop
  have h₁ := gaussian_integral_bound ht
  constructor
  · rw [line_one]
    gcongr
    calc
      _ ≤ ∫ x in -π..π, exp 4 * gaussian t x := by
        apply intervalIntegral.integral_mono_on interval_order.le
          ((continuous_weight t).mul continuous_cos |>.intervalIntegrable _ _)
          ((continuous_const.mul hg).intervalIntegrable _ _)
        intro x hx
        exact (mul_le_of_le_one_right (exp_pos _).le (cos_le_one x)).trans (weight_bound ht hx)
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; gcongr
  · rw [line_diff, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    gcongr
    calc
      _ ≤ ∫ x in -π..π, exp 4 * gaussian t x := by
        apply intervalIntegral.integral_mono_on interval_order.le
          (by unfold weight gap; exact Continuous.intervalIntegrable (by fun_prop) _ _)
          ((continuous_const.mul hg).intervalIntegrable _ _)
        exact fun x hx => weight_gap_bound ht hx
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; gcongr

theorem limit_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, 0 < t → 0 < relaxBondKLimit t ∧ relaxBondKLimit t ≤ C / (1 + t) ^ 2 := by
  refine ⟨2 * (exp 4 / (2 * π)) ^ 2 * (π / (2 / π ^ 2)), by positivity, ?_⟩
  intro t ht
  have hp := line_one_pos ht
  have hd := line_diff_pos t
  have hb := line_bounds ht.le
  unfold relaxBondKLimit
  refine ⟨by positivity, ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < (1 + t) ^ 2)).mpr
  have hm := mul_le_mul hb.1 hb.2 (by positivity) (by positivity)
  have hs := sq_sqrt (show 0 ≤ π / (2 / π ^ 2 * (1 + t)) by positivity)
  have he : (exp 4 * √(π / (2 / π ^ 2 * (1 + t))) / (2 * π)) *
      (exp 4 * √(π / (2 / π ^ 2 * (1 + t))) / (2 * π)) =
        (exp 4 / (2 * π)) ^ 2 * (π / (2 / π ^ 2 * (1 + t))) := by
    calc
      _ = (exp 4 / (2 * π)) ^ 2 * √(π / (2 / π ^ 2 * (1 + t))) ^ 2 := by ring
      _ = _ := by rw [hs]
  rw [he] at hm
  calc
    _ = 2 * (1 + t) * (relaxBondLineHeat t 1 *
      ((1 + t) * (relaxBondLineHeat t 0 - relaxBondLineHeat t 1))) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (1 + t))).trans_eq
      field_simp

theorem limit_continuous : Continuous relaxBondKLimit := by
  have h (j : ℤ) : Continuous (fun t => relaxBondLineHeat t j) := by
    unfold relaxBondLineHeat
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  unfold relaxBondKLimit
  exact continuous_const.mul (h 1) |>.mul ((h 0).sub (h 1))

theorem limit_integrable : IntegrableOn relaxBondKLimit (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := limit_bound
  have hM : IntegrableOn (fun t : ℝ => C * (t + 1) ^ (-2 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : -(1 : ℝ) < 0)).const_mul C
  refine hM.mono' limit_continuous.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have hpos : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_pos (h t hpos).1, Real.rpow_neg (by positivity)]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [div_eq_mul_inv, add_comm (1 : ℝ) t] using (h t hpos).2

end

end SigmaModel.RelaxBondLatticeLimit
