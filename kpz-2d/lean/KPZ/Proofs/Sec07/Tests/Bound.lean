module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec07.Tests.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrated Taylor estimates for the normalised height. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.NormalizedTest

private theorem abs_pair_le_on {μ : Measure Plane} {f g : Plane → ℝ}
    (hf : Integrable f μ) {R : ℝ} (hb : ∀ᵐ x ∂μ, |g x| ≤ R) :
    |∫ x, f x * g x ∂μ| ≤ (∫ x, |f x| ∂μ)*R := by
  rw [← integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (fun x => f x * g x)).trans ?_
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hf.abs.mul_const R)
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem test_taylor {μ : Measure Plane} [IsFiniteMeasure μ]
    {h w : Plane → ℝ} (hh : Integrable h μ) (hw : Integrable w μ)
    (hw₀ : ∀ x, 0 ≤ w x) (hm : (∫ x, w x ∂μ) = 1) (hz : (∫ x, h x ∂μ) = 0)
    {K : ℝ} (hK : 0 ≤ K) (hKh : (∫ x, |h x| ∂μ) ≤ K)
    (hKw : ∀ x, |h x| ≤ K*w x)
    {f : Plane → ℝ} (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x, |f x| ≤ R) :
    |(∫ x, h x * Real.exp (f x) ∂μ) / (∫ x, w x * Real.exp (f x) ∂μ) -
      ((∫ x, h x*f x ∂μ) + (1/2 : ℝ)*(∫ x, h x*f x^2 ∂μ) -
        (∫ x, h x*f x ∂μ)*(∫ x, w x*f x ∂μ))| ≤ 24*K*R^3 := by
  let A := ∫ x, h x*f x ∂μ
  let B := (1/2 : ℝ)*(∫ x, h x*f x^2 ∂μ)
  let b := ∫ x, w x*f x ∂μ
  let N := ∫ x, h x * Real.exp (f x) ∂μ
  let D := ∫ x, w x * Real.exp (f x) ∂μ
  change |N/D - (A+B-A*b)| ≤ _
  have absw (x : Plane) : |w x| = w x := abs_of_nonneg (hw₀ x)
  have hA : |A| ≤ K*R := (abs_pair_le_on hh (Filter.Eventually.of_forall hb)).trans
    (mul_le_mul_of_nonneg_right hKh hR)
  have hB : |B| ≤ K*R^2 := by
    have hh₂ := (abs_pair_le_on hh (g := fun x => f x^2) (R := R^2)
      (Filter.Eventually.of_forall fun x => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
        gcongr
        exact hb x)).trans (mul_le_mul_of_nonneg_right hKh (sq_nonneg R))
    dsimp only [B]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith only [hh₂, abs_nonneg (∫ x, h x*f x^2 ∂μ)]
  have hb' : |b| ≤ R := by
    have he := abs_pair_le_on hw (Filter.Eventually.of_forall hb)
    simpa only [absw, hm, one_mul] using he
  have weighted {a : Plane → ℝ} (ha : Integrable a μ) {g : Plane → ℝ}
      (hg : Measurable g) {C : ℝ} (_hC : 0 ≤ C) (hbound : ∀ x, |g x| ≤ C) :
      Integrable (fun x => a x*g x) μ := by
    refine (ha.abs.mul_const C).mono' (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)
  have hb₂ (x : Plane) : |f x ^ 2| ≤ R^2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
    gcongr
    exact hb x
  have hbexp (x : Plane) : |Real.exp (f x)| ≤ Real.exp R := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))
  have expi {a : Plane → ℝ} (ha : Integrable a μ) :
      Integrable (fun x => a x * Real.exp (f x)) μ :=
    weighted ha hf.exp (Real.exp_pos _).le hbexp
  have lower : Real.exp (-R) ≤ D := by
    calc
      _ = ∫ x, w x * Real.exp (-R) ∂μ := by rw [integral_mul_const, hm, one_mul]
      _ ≤ _ := integral_mono (hw.mul_const _) (expi hw) fun x =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((abs_le.mp (hb x)).1)) (hw₀ x)
  by_cases hsmall : R ≤ 1
  · have hD : 1/3 ≤ D := by
      refine le_trans ?_ ((Real.exp_le_exp.mpr (neg_le_neg hsmall)).trans lower)
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      convert Real.exp_one_lt_three.le using 1
      norm_num
    have hN : |N - (A+B)| ≤ K*R^3 := by
      have he : N - (A+B) = ∫ x, h x * (Real.exp (f x) - (f x + f x^2/2 + 1)) ∂μ := by
        have h₁ := weighted hh hf hR hb
        have h₂ := (weighted hh (hf.pow_const 2) (sq_nonneg R) hb₂).div_const 2
        have hs := integral_sub (expi hh) ((h₁.add h₂).add hh)
        simp only [Pi.add_apply] at hs
        simp only [mul_sub, mul_add, mul_one, ← mul_div_assoc]
        have ha := integral_add (h₁.add h₂) hh
        have ha₂ := integral_add h₁ h₂
        simp only [Pi.add_apply] at ha ha₂
        rw [hs, ha, ha₂, integral_div, hz]
        dsimp only [N, A, B]
        ring
      rw [he]
      exact (abs_pair_le_on hh (Filter.Eventually.of_forall fun x =>
        exp_quadratic_error (hb x) hsmall)).trans
        (mul_le_mul_of_nonneg_right hKh (pow_nonneg hR 3))
    have hDb : |D - 1 - b| ≤ R^2 := by
      have he : D - 1 - b = ∫ x, w x * (Real.exp (f x) - 1 - f x) ∂μ := by
        simp_rw [mul_sub, mul_one]
        have he := integral_sub ((expi hw).sub hw) (weighted hw hf hR hb)
        simp only [Pi.sub_apply] at he
        rw [he, integral_sub (expi hw) hw, hm]
      rw [he]
      simpa only [absw, hm, one_mul] using
        (abs_pair_le_on hw (Filter.Eventually.of_forall fun x => exp_linear_error (hb x) hsmall))
    exact quotient_error hR hsmall hD hA hB hb' hN hDb
  · have hD := (Real.exp_pos _).trans_le lower
    have hN : |N/D| ≤ K := by
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      calc
        _ ≤ ∫ x, ‖h x * Real.exp (f x)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, K * (w x * Real.exp (f x)) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((expi hw).const_mul _) 
          exact Filter.Eventually.of_forall fun x => by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hKw x) (Real.exp_pos _).le
        _ = _ := integral_const_mul _ _
    have hAb : |A*b| ≤ K*R^2 := by
      rw [abs_mul]
      calc
        _ ≤ (K*R)*R := mul_le_mul hA hb' (abs_nonneg _) (mul_nonneg hK hR)
        _ = _ := by ring
    have hR₁ : 1 ≤ R := le_of_lt (lt_of_not_ge hsmall)
    have hR₂ : R ≤ R^2 := by nlinarith only [mul_nonneg hR (sub_nonneg.mpr hR₁)]
    have hR₃ : R^2 ≤ R^3 := by nlinarith only [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hR₁)]
    have htri (x y : ℝ) : |x-y| ≤ |x|+|y| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
    calc
      _ ≤ |N/D| + (|A|+|B|+|A*b|) :=
        (htri ..).trans (add_le_add_right ((htri ..).trans (add_le_add_left (abs_add_le ..) _)) _)
      _ ≤ K + (K*R + K*R^2 + K*R^2) := by linarith only [hN,hA,hB,hAb]
      _ ≤ 24*K*R^3 := by
        have := mul_le_mul_of_nonneg_left hR₁ hK
        have := mul_le_mul_of_nonneg_left hR₂ hK
        have := mul_le_mul_of_nonneg_left hR₃ hK
        nlinarith only [‹K*1 ≤ K*R›, ‹K*R ≤ K*R^2›, ‹K*R^2 ≤ K*R^3›,
          mul_nonneg hK (pow_nonneg hR 3)]

end KPZ.NormalizedTest
