module

public import KPZ.Defs.Growth
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-! Smoothing the stationary input, using the weighted envelope in Step 1
of Lemma 8.11. -/

open MeasureTheory

namespace KPZ.BoundedInputProof

open Foundations.HeightHeat

private theorem weighted_young {z Λ : ℝ} (hz : 0 ≤ z) (hΛ : 0 ≤ Λ) :
    Λ * (1 + z) ^ (9 / 10 : ℝ) ≤ z ^ 2 / 16 + 5000 * (1 + Λ ^ (20 / 11 : ℝ)) := by
  have hbase : (1 + z) ^ (9 / 10 : ℝ) ≤ 2 * (1 + z ^ (9 / 10 : ℝ)) := by
    rcases le_total z 1 with h | h
    · have h₁ := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + z)
          (show 1 + z ≤ 2 by linarith) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have h₂ : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (9 / 10 : ℝ) ≤ 1)
      linarith only [h₁, h₂, Real.rpow_nonneg hz (9 / 10)]
    · have h₁ := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + z)
          (show 1 + z ≤ 2 * z by linarith) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      rw [Real.mul_rpow (by norm_num) hz] at h₁
      have h₂ : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (9 / 10 : ℝ) ≤ 1)
      linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hz (9 / 10))]
  have hpq : (20 / 9 : ℝ).HolderConjugate (20 / 11) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (div_nonneg hz (by norm_num : (0 : ℝ) ≤ 32)) (9 / 10))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hΛ) hpq
  have hs : ((z / 32) ^ (9 / 10 : ℝ)) ^ (20 / 9 : ℝ) = (z / 32) ^ 2 := by
    rw [← Real.rpow_mul (by positivity), show (9 / 10 : ℝ) * (20 / 9) = 2 by norm_num,
      Real.rpow_two]
  rw [hs, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hΛ] at hy
  have ha : (32 : ℝ) ^ (9 / 10 : ℝ) ≤ 32 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have he : z ^ (9 / 10 : ℝ) = (z / 32) ^ (9 / 10 : ℝ) * (32 : ℝ) ^ (9 / 10 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  have hc : (64 : ℝ) ^ (20 / 11 : ℝ) ≤ 4096 := by
    calc
      _ ≤ (64 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_two]; norm_num
  have hΛ' : Λ ≤ 1 + Λ ^ (20 / 11 : ℝ) := by
    rcases le_total Λ 1 with h | h
    · linarith [Real.rpow_nonneg hΛ (20 / 11)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 : ℝ) ≤ 20 / 11)
      rw [Real.rpow_one] at this
      linarith
  have hl : 2 * Λ * z ^ (9 / 10 : ℝ) ≤ (z / 32) ^ (9 / 10 : ℝ) * (64 * Λ) := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right ha
      (mul_nonneg hΛ (Real.rpow_nonneg (div_nonneg hz (by norm_num : (0 : ℝ) ≤ 32)) (9 / 10)))]
  nlinarith only [hy, hl, hΛ', mul_le_mul_of_nonneg_left hbase hΛ,
    mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hΛ (20 / 11)), sq_nonneg z,
    Real.rpow_nonneg hΛ (20 / 11)]

private theorem kernel_ge_unit {s : ℝ} (hs : 1 ≤ s) (x : Plane) :
    heatKernel 1 x / s ≤ heatKernel s x := by
  have hs0 := zero_lt_one.trans_le hs
  rw [heatKernel, heatKernel, mul_one]
  rw [show (2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * 1)) / s =
      (2 * Real.pi * s)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * 1)) by field_simp]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  have he := div_le_div_of_nonneg_left (sq_nonneg ‖x‖)
    (show (0 : ℝ) < 2 * 1 by norm_num) (by linarith : 2 * 1 ≤ 2 * s)
  simpa only [neg_div, neg_le_neg_iff] using he

/-- Smooth heat increments controlled by the weighted input envelope
at the scales in Step 1 of the proof of Lemma 8.11. -/
public theorem heat_increment {g : Plane → ℝ} (hg : Measurable g)
    {B : ℝ} (hgB : ∀ x, g x ≤ B)
    {r t h Λ s : ℝ} (hr : 0 < r) (ht : 1 ≤ t) (hh : h = r ^ 2 / t) (hh1 : 1 ≤ h)
    (hΛ : 0 ≤ Λ) (hs : 1 ≤ s) (hst : s ≤ 4 * t)
    (henv : ∀ x, |smoothedHeight 1 g x - smoothedHeight 1 g 0| ≤
      h * Λ * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ)) :
    -Real.log s ≤ smoothedHeight s g 0 - smoothedHeight 1 g 0 ∧
    smoothedHeight s g 0 - smoothedHeight 1 g 0 ≤ 5001 * h * (1 + Λ ^ (20 / 11 : ℝ)) := by
  have hs0 := zero_lt_one.trans_le hs
  have ht0 := zero_lt_one.trans_le ht
  have hpos := average_pos hs0 hg hgB 0
  have hpos1 := average_pos one_pos hg hgB 0
  constructor
  · have hm := integral_mono ((average_integrable one_pos hg hgB 0).div_const s)
        (average_integrable hs0 hg hgB 0)
        (fun x => show heatKernel 1 (0 - x) * Real.exp (g x) / s ≤ _ by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (kernel_ge_unit hs _) (Real.exp_pos _).le)
    rw [integral_div] at hm
    have hl := Real.log_le_log (div_pos hpos1 hs0) hm
    rw [Real.log_div hpos1.ne' hs0.ne'] at hl
    unfold smoothedHeight
    linarith only [hl]
  by_cases he : s = 1
  · subst s
    rw [sub_self]
    positivity
  have hσ : 0 < s - 1 := sub_pos.mpr (lt_of_le_of_ne hs (Ne.symm he))
  let G (x : Plane) := smoothedHeight 1 g x - smoothedHeight 1 g 0
  have hGmeas : Measurable G := by
    change Measurable (fun x => Real.log (heatAverage 1 (fun y => Real.exp (g y)) x) - _)
    exact ((measurable_heatAverage 1 (Real.measurable_exp.comp hg)).log).sub measurable_const
  have hGupper : ∀ x, G x ≤ B - smoothedHeight 1 g 0 := by
    intro x
    have hb := (heatAverage_bounds one_pos (Real.measurable_exp.comp hg)
      (A := 0) (fun y => (Real.exp_pos (g y)).le)
      (fun y => Real.exp_le_exp.mpr (hgB y)) x).2
    exact sub_le_sub_right (by
      simpa only [smoothedHeight, Real.log_exp] using Real.log_le_log (average_pos one_pos hg hgB x) hb) _
  have hid : (∫ x, heatKernel (s - 1) (0 - x) * Real.exp (G x)) =
      (∫ x, heatKernel s (0 - x) * Real.exp (g x)) / Real.exp (smoothedHeight 1 g 0) := by
    have hcomp := heatAverage_comp (Real.measurable_exp.comp hg)
        (fun x => by
          change |Real.exp (g x)| ≤ Real.exp B
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (hgB x))
        hσ one_pos (0 : Plane)
    rw [sub_add_cancel] at hcomp
    simp only [G, Real.exp_sub]
    simp_rw [← mul_div_assoc, integral_div]
    congr 1
    change (∫ x, heatKernel (s - 1) (0 - x) * Real.exp (smoothedHeight 1 g x)) =
      heatAverage s (Real.exp ∘ g) 0
    rw [← hcomp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg (heatKernel (s - 1) (0 - x) * ·)
      (Real.exp_log (average_pos one_pos hg hgB x))
  let A := 5000 * h * (1 + Λ ^ (20 / 11 : ℝ))
  have hpoint (x : Plane) : G x ≤ ‖x‖ ^ 2 / (4 * (s - 1)) + A := by
    have hY := mul_le_mul_of_nonneg_left (weighted_young (div_nonneg (norm_nonneg x) hr.le) hΛ)
      (show 0 ≤ h by linarith)
    have hscale : h * (‖x‖ / r) ^ 2 = ‖x‖ ^ 2 / t := by rw [hh]; field_simp
    have hquad : h * ((‖x‖ / r) ^ 2 / 16) ≤ ‖x‖ ^ 2 / (4 * (s - 1)) := by
      rw [← mul_div_assoc, hscale, div_div, mul_comm t]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have henv' := (le_abs_self (G x)).trans (henv x)
    change G x ≤ _
    dsimp only [A]
    nlinarith only [hY, hquad, henv']
  have hdom (x : Plane) : heatKernel (s - 1) (0 - x) * Real.exp (G x) ≤
      (2 * Real.exp A) * heatKernel (2 * (s - 1)) (0 - x) := by
    calc
      _ ≤ heatKernel (s - 1) (0 - x) * Real.exp (‖x‖ ^ 2 / (4 * (s - 1)) + A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpoint x)) (kernel_pos hσ _).le
      _ = _ := by
        simp only [heatKernel, zero_sub, norm_neg]
        rw [mul_assoc ((2 * Real.pi * (s - 1))⁻¹), ← Real.exp_add]
        have hexp : -‖x‖ ^ 2 / (2 * (s - 1)) + (‖x‖ ^ 2 / (4 * (s - 1)) + A) =
            -‖x‖ ^ 2 / (2 * (2 * (s - 1))) + A := by field_simp; ring
        rw [hexp, Real.exp_add]
        have hc : 2 * (2 * Real.pi * (2 * (s - 1)))⁻¹ = (2 * Real.pi * (s - 1))⁻¹ := by
          field_simp [Real.pi_ne_zero]
        rw [← hc]
        ring
  have hi := integral_mono (average_integrable hσ hGmeas hGupper 0)
    ((kernel_integrable (show 0 < 2 * (s - 1) by positivity) 0).const_mul _) hdom
  rw [hid, integral_const_mul, kernel_mass (by positivity), mul_one] at hi
  have hl := Real.log_le_log (div_pos hpos (Real.exp_pos _)) hi
  rw [Real.log_div hpos.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hl
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  change Real.log (∫ x, heatKernel s (0 - x) * Real.exp (g x)) - _ ≤ _
  dsimp only [A] at hl
  nlinarith only [hl, hlog, hh1, mul_nonneg (zero_le_one.trans hh1) (Real.rpow_nonneg hΛ (20 / 11))]

end KPZ.BoundedInputProof
