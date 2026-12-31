module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Gaussian density comparisons in the units of the earlier smoothing time
(the proof of Lemma 6.5). -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Contraction

private theorem abs_exp_sub_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a-b| := by
  have h (x y : ℝ) (hxy : x ≤ y) :
      ‖Real.exp y - Real.exp x‖ ≤ Real.exp y * ‖y-x‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => Real.differentiable_exp.differentiableAt) (C := Real.exp y)
      (fun z hz => ?_) (convex_Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hz.2
  rcases le_total b a with hab | hab
  · simpa only [Real.norm_eq_abs, max_eq_left hab] using h b a hab
  · simpa only [Real.norm_eq_abs, max_eq_right hab, abs_sub_comm a b,
      abs_sub_comm (Real.exp a) (Real.exp b)] using h a b hab

private theorem poly_gaussian (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^3 ≤ 256 * Real.exp (x^2/8) := by
  have h₁ := Real.add_one_le_exp (x^2/16)
  have he : Real.exp (x^2/8) = Real.exp (x^2/16)^2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have h₂ : (1+x^2/16)^2 ≤ Real.exp (x^2/8) := by
    rw [he]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) _
  calc
    _ ≤ 256 * (1+x^2/16)^2 := by
      nlinarith only [sq_nonneg (x-2), sq_nonneg (x^2-8*x),
        mul_nonneg hx (sq_nonneg (x-2))]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by norm_num)

private theorem shifted_exponent_le {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≤ 1)
    (x m : Plane) (hm : ‖m‖ ≤ 1) :
    -‖x-m‖^2 / (2*v) ≤ 1 - ‖x‖^2 / 4 := by
  have htri : ‖x‖ ≤ ‖x-m‖ + 1 := by
    have h := norm_add_le (x-m) m
    rw [sub_add_cancel] at h
    linarith only [h, hm]
  have hsq := pow_le_pow_left₀ (norm_nonneg x) htri 2
  calc
    _ ≤ -‖x-m‖^2 / 2 := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hv₁])
    _ ≤ _ := by nlinarith only [hsq, sq_nonneg (‖x-m‖ - 1)]

private theorem shifted_exponent_sub {v : ℝ} (hv : 1/2 ≤ v) (hv₁ : v ≤ 1)
    (x m : Plane) (hm : ‖m‖ ≤ 1) :
    |-‖x-m‖^2 / (2*v) - (-‖x‖^2 / 2)| ≤
      3 * (‖m‖ + (1-v)) * (1+‖x‖)^2 := by
  have hv₀ : 0 < v := by linarith only [hv]
  have ha : -(‖x-m‖)^2 / (2*v) - (-(‖x‖)^2 / 2) =
      ((‖x‖-‖x-m‖)*(‖x‖+‖x-m‖) - (1-v)*‖x‖^2) / (2*v) := by
    field_simp
    ring
  have hd : |‖x‖-‖x-m‖| ≤ ‖m‖ := by
    have h := abs_norm_sub_norm_le x (x-m)
    rwa [sub_sub_cancel] at h
  have hsum : ‖x‖ + ‖x-m‖ ≤ 2*(1+‖x‖) :=
    by linarith only [norm_sub_le x m, hm]
  have hpoly : 2*(1+‖x‖) ≤ 3*(1+‖x‖)^2 := by
    nlinarith only [norm_nonneg x, sq_nonneg ‖x‖]
  have hsq : ‖x‖^2 ≤ 3*(1+‖x‖)^2 := by
    nlinarith only [norm_nonneg x, sq_nonneg ‖x‖]
  rw [ha, abs_div, abs_of_pos (by positivity : 0 < 2*v)]
  refine (div_le_self (abs_nonneg _) (by linarith only [hv])).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖x-m‖),
    abs_of_nonneg (sub_nonneg.mpr hv₁), abs_of_nonneg (sq_nonneg ‖x‖)]
  calc
    _ ≤ ‖m‖ * (3*(1+‖x‖)^2) + (1-v) * (3*(1+‖x‖)^2) :=
      add_le_add (mul_le_mul hd (hsum.trans hpoly) (by positivity) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hv₁))
    _ = _ := by ring

/-- A common integrable envelope for the Gaussian difference with a bounded shift. -/
public theorem gaussian_density_difference {v : ℝ} (hv : 1/2 ≤ v) (hv₁ : v ≤ 1)
    (x m : Plane) (hm : ‖m‖ ≤ 1) :
    (1+‖x‖) * |heatKernel v (x-m) - heatKernel 1 x| ≤
      (8192 * Real.exp 1) * (‖m‖ + (1-v)) * heatKernel 4 x := by
  have hv₀ : 0 < v := by linarith only [hv]
  let a := -‖x-m‖^2 / (2*v)
  let b := -‖x‖^2 / 2
  let k := (2 * Real.pi)⁻¹
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have ha : a ≤ 1 - ‖x‖^2 / 4 := shifted_exponent_le hv₀ hv₁ x m hm
  have hb : b ≤ 1 - ‖x‖^2 / 4 := by dsimp only [b]; nlinarith only [sq_nonneg ‖x‖]
  let e := Real.exp (1 - ‖x‖^2 / 4)
  have hea : Real.exp a ≤ e := Real.exp_le_exp.mpr ha
  have hed : |Real.exp a - Real.exp b| ≤ e * (3*(‖m‖+(1-v))*(1+‖x‖)^2) :=
    (abs_exp_sub_le a b).trans (mul_le_mul (Real.exp_le_exp.mpr (max_le ha hb))
      (shifted_exponent_sub hv hv₁ x m hm) (abs_nonneg _) (Real.exp_pos _).le)
  have hvinv : v⁻¹ - 1 ≤ 2 * (1-v) := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hv₀]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv₁) (show 0 ≤ 2*v-1 by linarith only [hv])]
  have hvnn : 0 ≤ v⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hv₀ |>.mpr hv₁)
  have heq : heatKernel v (x-m) - heatKernel 1 x =
      k * ((v⁻¹ - 1)*Real.exp a + (Real.exp a - Real.exp b)) := by
    simp only [heatKernel, k, a, b, mul_inv, mul_one]
    ring
  have hn := norm_nonneg x
  have hmon : (1+‖x‖) ≤ (1+‖x‖)^3 := by
    nlinarith only [hn, sq_nonneg ‖x‖, mul_nonneg hn (sq_nonneg ‖x‖)]
  have hω : 0 ≤ ‖m‖+(1-v) := add_nonneg (norm_nonneg _) (sub_nonneg.mpr hv₁)
  have hd := mul_le_mul hvinv hea (Real.exp_pos _).le (by positivity : 0 ≤ 2*(1-v))
  have hδ : 2*(1-v) ≤ 2*(‖m‖+(1-v)) := by linarith only [norm_nonneg m]
  rw [heq, abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ (1+‖x‖) * (k * ((2*(1-v))*e + e * (3*(‖m‖+(1-v))*(1+‖x‖)^2))) := by
      gcongr
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg hvnn, abs_of_pos (Real.exp_pos a)]
      exact add_le_add hd hed
    _ ≤ 8*k*e*(‖m‖+(1-v))*(1+‖x‖)^3 := by
      have hh := mul_le_mul_of_nonneg_right hδ (show 0 ≤ e from (Real.exp_pos _).le)
      have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity : 0 ≤ 1+‖x‖) hk)
      have hh'' := mul_le_mul_of_nonneg_left hmon
        (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*k) (show 0 ≤ e from (Real.exp_pos _).le)) hω)
      linarith only [hh', hh'', show 0 ≤ 3*k*e*(‖m‖+(1-v))*(1+‖x‖)^3 by positivity]
    _ ≤ 8*k*e*(‖m‖+(1-v))*(256*Real.exp (‖x‖^2/8)) :=
      mul_le_mul_of_nonneg_left (poly_gaussian ‖x‖ hn) (by positivity)
    _ = _ := by
      rw [show e = Real.exp 1 * Real.exp (-‖x‖^2/4) from by
        dsimp only [e]; rw [← Real.exp_add]; congr 1; ring]
      have he : Real.exp (-‖x‖^2/4) * Real.exp (‖x‖^2/8) =
          Real.exp (-‖x‖^2 / (2 * 4)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heatKernel, ← he]
      simp only [k, mul_inv]
      ring

end KPZ.Contraction
