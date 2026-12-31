module

public import Phi44Eps.Proofs.S1112.Rate.CovPair
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# Pointwise comparison for the covariance calculation

Paper lines 4081 and 4083–4098. Both finite-length mean functions and
the covariance are compared through the same smooth source.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

private theorem ofReal_abs_sub_chain (x y z w : ℝ) :
    ENNReal.ofReal |x - w| ≤ ENNReal.ofReal |x - y| +
      ENNReal.ofReal |w - z| + ENNReal.ofReal |y - z| := by
  have h : |x - w| ≤ |x - y| + |w - z| + |y - z| := by
    calc
      _ = |((x - y) - (w - z)) + (y - z)| := by congr 1; ring
      _ ≤ |(x-y)-(w-z)| + |y-z| := abs_add_le ((x-y)-(w-z)) (y-z)
      _ ≤ _ := add_le_add (abs_sub (x-y) (w-z)) le_rfl
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (by rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)])

theorem left_le_scaled_sum {J : ℝ} (hJ : 1 ≤ J) (D E : ℝ≥0∞) :
    D ≤ ENNReal.ofReal J * (D + E) := by
  calc
    D ≤ D + E := le_self_add
    _ = 1 * (D + E) := by rw [one_mul]
    _ ≤ _ := mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hJ) _

theorem right_le_scaled_sum {J : ℝ} (hJ : 1 ≤ J) (D E : ℝ≥0∞) :
    E ≤ ENNReal.ofReal J * (D + E) := by
  rw [add_comm]
  exact left_le_scaled_sum hJ E D

variable {ε R S a : ℝ} {g : ℝ≥0∞}

theorem point_mean_error (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hw : CriticalObjectsWellDefined ε g)
    {f h : Space → ℝ} (hf : IsC2Test a f) (ha : 1 ≤ a) (hh : IsC2Source h)
    {k k' : Field} (hk : IsSource k) (hk' : IsSource k')
    {C d e : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hRateR : |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80)
    (hRateS : |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f] - fixedWDeriv ε h ![a⁻¹ • f]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80) :
    ENNReal.ofReal |(∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R k) -
      ∫ φ, rescaledField ε S f φ ∂criticalCutLaw ε g S k'| ≤
      observationError ε g R a f k h + observationError ε g S a f k' h +
        ENNReal.ofReal (a ^ 2 * C * (d + e) * (1 + a + c2Amplitude h 0) ^ 80) := by
  have h1 := mean_shift_error hε hgb hR hw hf hh hk 0
  have h2 := mean_shift_error hε hgb hS hw hf hh hk' 0
  simp only [zero_smul, add_zero] at h1 h2
  have h3 := smooth_pair_error hf ha hR hS hC hd he hh (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (by simpa only [zero_smul, add_zero] using hRateR) (by simpa only [zero_smul, add_zero] using hRateS)
  simp only [zero_smul, add_zero] at h3
  have h4 : a * C * (d + e) * (1 + a + c2Amplitude h 0) ^ 80 ≤
      a ^ 2 * C * (d + e) * (1 + a + c2Amplitude h 0) ^ 80 := by
    have h : a ≤ a ^ 2 := by simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right ha (zero_le_one.trans ha)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hC) (add_nonneg hd he)) (by positivity)
  generalize (∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R k) = x at h1 ⊢
  generalize (∫ φ, rescaledField ε S f φ ∂criticalCutLaw ε g S k') = w at h2 ⊢
  generalize (∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (unitSource ε R h)) = y at h1 h3
  generalize (∫ φ, rescaledField ε S f φ ∂criticalCutLaw ε g S (unitSource ε S h)) = z at h2 h3
  exact (ofReal_abs_sub_chain x y z w).trans (add_le_add (add_le_add h1 h2) (ENNReal.ofReal_le_ofReal (h3.trans h4)))

theorem point_cov_error (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hw : CriticalObjectsWellDefined ε g)
    {f q h : Space → ℝ} (hf : IsC2Test a f) (hq : IsC2Test a q) (ha : 1 ≤ a) (hh : IsC2Source h)
    {k k' : Field} (hk : IsSource k) (hk' : IsSource k')
    {C W d e : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hwRf : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hwRq : ∑' z, influenceWeight ε g R a q z ≤ ENNReal.ofReal W)
    (hwSf : ∑' z, influenceWeight ε g S a f z ≤ ENNReal.ofReal W)
    (hwSq : ∑' z, influenceWeight ε g S a q z ≤ ENNReal.ofReal W)
    (hRateR : |runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f, a⁻¹ • q] - fixedWDeriv ε h ![a⁻¹ • f, a⁻¹ • q]| ≤ C * d * (1 + c2Amplitude h 0) ^ 80)
    (hRateS : |runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f, a⁻¹ • q] - fixedWDeriv ε h ![a⁻¹ • f, a⁻¹ • q]| ≤ C * e * (1 + c2Amplitude h 0) ^ 80) :
    ENNReal.ofReal |conditionalCov ε g R f q k - conditionalCov ε g S f q k'| ≤
      ENNReal.ofReal (max 1 (16 * Real.exp (2 * a * W))) *
        (observationError ε g R a f k h + observationError ε g R a q k h) +
      ENNReal.ofReal (max 1 (16 * Real.exp (2 * a * W))) *
        (observationError ε g S a f k' h + observationError ε g S a q k' h) +
      ENNReal.ofReal (a ^ 2 * C * (d + e) * (1 + a + c2Amplitude h 0) ^ 80) := by
  have h1 := (conditional_cov_error hε hgb hR hw hf hq hh hk hW hwRf hwRq).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right (1 : ℝ) (16 * Real.exp (2 * a * W)))) _)
  have h2 := (conditional_cov_error hε hgb hS hw hf hq hh hk' hW hwSf hwSq).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right (1 : ℝ) (16 * Real.exp (2 * a * W)))) _)
  have h3 : |conditionalCov ε g R f q (unitSource ε R h) -
      conditionalCov ε g S f q (unitSource ε S h)| ≤
        a ^ 2 * C * (d + e) * (1 + a + c2Amplitude h 0) ^ 80 := by
    rw [cov_eq_scaled_running hR ha hf hq, cov_eq_scaled_running hS ha hf hq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hA := BackPath.c2Amplitude_nonneg h (0 : Space)
    generalize runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f, a⁻¹ • q] = x at *
    generalize runningWDeriv ε g (criticalMass ε g) S h ![a⁻¹ • f, a⁻¹ • q] = y at *
    generalize fixedWDeriv ε h ![a⁻¹ • f, a⁻¹ • q] = z at *
    generalize c2Amplitude h 0 = A at *
    have hDiff : |x - y| ≤ (C * d + C * e) * (1 + A) ^ 80 := by
      calc
        _ ≤ |x-z| + |y-z| := by rw [abs_sub_comm y z]; exact abs_sub_le x z y
        _ ≤ _ := (add_le_add hRateR hRateS).trans_eq (by rw [add_mul])
    refine (mul_le_mul_of_nonneg_left hDiff (sq_nonneg _)).trans ?_
    calc
      _ = a ^ 2 * C * (d + e) * (1 + A) ^ 80 := by
        generalize (1 + A) ^ 80 = p
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
  generalize conditionalCov ε g R f q k = x at h1 ⊢
  generalize conditionalCov ε g S f q k' = w at h2 ⊢
  generalize conditionalCov ε g R f q (unitSource ε R h) = y at h1 h3
  generalize conditionalCov ε g S f q (unitSource ε S h) = z at h2 h3
  exact (ofReal_abs_sub_chain x y z w).trans (add_le_add (add_le_add h1 h2) (ENNReal.ofReal_le_ofReal h3))

end Phi44Eps.Proofs.AverageRates
