module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two-sided exponential estimate for Lemma 8.19 (paper line 2496). -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Subgauss

private theorem abs_pow_le_exp (x a p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    |x| ^ p ≤ a ^ p * Real.exp (p / a * |x| - p) := by
  by_cases hx : x = 0
  · rw [hx, abs_zero, Real.zero_rpow hp.ne']
    positivity
  have hx' : 0 < |x| := abs_pos.mpr hx
  have hd := Real.log_le_sub_one_of_pos (div_pos hx' ha)
  rw [Real.log_div hx'.ne' ha.ne'] at hd
  have he := mul_le_mul_of_nonneg_right hd hp.le
  rw [Real.rpow_def_of_pos hx', Real.rpow_def_of_pos ha, ← Real.exp_add, Real.exp_le_exp]
  linarith only [he, show p / a * |x| = |x| / a * p by ring]

private theorem exp_abs_le (s x : ℝ) :
    Real.exp (s * |x|) ≤ Real.exp (s * x) + Real.exp (-s * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Two-sided exponential moments control the lower integral of every real power at least two. -/
public theorem moment_of_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {ε s : ℝ} (hε : 0 < ε) (hs : 2 ≤ s)
    (hi : ∀ t : ℝ, Integrable (fun x => Real.exp (t * X x)) μ)
    (he : ∀ t : ℝ, (∫ x, Real.exp (t * X x) ∂μ) ≤ 2 * Real.exp (ε * t ^ 2)) :
    eLpNorm' X s μ ≤ ENNReal.ofReal (2 * Real.sqrt (ε * s)) := by
  have hs₀ : 0 < s := by linarith
  let a := Real.sqrt (ε * s)
  have ha : 0 < a := Real.sqrt_pos.2 (mul_pos hε hs₀)
  let t := s / a
  let D (x : Ω) := Real.exp (t * X x) + Real.exp (-t * X x)
  let A := a ^ s * Real.exp (-s)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdom (x : Ω) : |X x| ^ s ≤ A * D x := by
    refine (abs_pow_le_exp (X x) a s ha hs₀).trans_eq ?_ |>.trans
      (mul_le_mul_of_nonneg_left (exp_abs_le t (X x)) hA)
    change a ^ s * Real.exp (t * |X x| - s) = _
    rw [sub_eq_neg_add, Real.exp_add, ← mul_assoc]
  have hiD : Integrable D μ := (hi t).add (hi (-t))
  have hiPow : Integrable (fun x => |X x| ^ s) μ :=
    (hiD.const_mul A).mono'
      (((Real.continuous_rpow_const hs₀.le).measurable.comp
        (continuous_abs.measurable.comp hX)).aestronglyMeasurable)
      (ae_of_all _ fun x => (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).trans_le (hdom x))
  have hcalc : ε * t ^ 2 = s := by
    change ε * (s / a)^2 = s
    rw [div_pow, ← mul_div_assoc, show a ^ 2 = ε * s from Real.sq_sqrt (by positivity)]
    field_simp
  have hpart : (∫ x, D x ∂μ) ≤ 4 * Real.exp s := by
    rw [show (∫ x, D x ∂μ) = _ from integral_add (hi t) (hi (-t))]
    have h₁ := he t
    have h₂ := he (-t)
    rw [hcalc] at h₁
    rw [neg_sq, hcalc] at h₂
    linarith only [h₁, h₂]
  have hbound : (∫ x, |X x| ^ s ∂μ) ≤ (2 * a) ^ s := by
    calc
      _ ≤ A * ∫ x, D x ∂μ := by rw [← integral_const_mul]; exact integral_mono hiPow (hiD.const_mul A) hdom
      _ ≤ A * (4 * Real.exp s) := mul_le_mul_of_nonneg_left hpart hA
      _ = 4 * a ^ s := by
        dsimp [A]
        rw [Real.exp_neg]
        field_simp
      _ ≤ (2 * a) ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ha.le _)
        simpa only [Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs
  have hcast (x : Ω) : ENNReal.ofReal (|X x| ^ s) = ‖X x‖ₑ ^ s := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs₀.le, ← Real.norm_eq_abs, ofReal_norm]
  unfold eLpNorm'
  simp_rw [← hcast]
  rw [← ofReal_integral_eq_lintegral_ofReal hiPow (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (one_div_nonneg.mpr hs₀.le)]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hbound
    (one_div_nonneg.mpr hs₀.le)).trans_eq (by
      rw [one_div, Real.rpow_rpow_inv (by positivity) hs₀.ne'])

end Phi44.Proofs.Subgauss
