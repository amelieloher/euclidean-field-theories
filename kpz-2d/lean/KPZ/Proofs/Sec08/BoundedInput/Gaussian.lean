module

public import KPZ.Defs.Plane
public import KPZ.Defs.Growth
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import KPZ.Proofs.Common.GaussianKernels

/-! Gaussian comparisons for Steps 3 and 4 of Lemma 8.11. -/

namespace KPZ.BoundedInputProof

open Foundations.HeightHeat

private theorem sq_norm_sub_bounds (x y : Plane) :
    (3 / 4 : ℝ) * ‖x‖ ^ 2 - 3 * ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
    ‖x - y‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 := by
  have hxy := norm_sub_le x y
  have hx : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hl := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hu := pow_le_pow_left₀ (norm_nonneg (x - y)) hxy 2
  constructor
  · nlinarith only [hl, sq_nonneg (‖x - y‖ / 2 - 3 * ‖y‖ / 2)]
  · nlinarith only [hu, sq_nonneg (‖x‖ - 2 * ‖y‖)]

/-- At time `t+1` with `h = r²/t`, a linear perturbation of the Gaussian exponent can
be bounded between a multiple of the unit kernel and a multiple of the kernel at `4t`. -/
public theorem perturbed_gaussian {t r h θ K : ℝ} (ht : 1 ≤ t) (hr : 0 < r)
    (hh : h = r ^ 2 / t) (hh1 : 1 ≤ h) (hθ : 1 ≤ θ) (hK : 0 ≤ K) (hlog : Real.log (t + 1) ≤ K * h)
    {x y : Plane} (hy : ‖y‖ ≤ 4 * r) {u : ℝ} (hu : |u| ≤ h * θ * (1 + ‖x‖ / r)) :
    Real.exp (-(K + 100) * h * θ ^ 2) * heatKernel 1 x ≤
        heatKernel (t + 1) (y - x) * Real.exp u ∧
    heatKernel (t + 1) (y - x) * Real.exp u ≤
        Real.exp (100 * h * θ ^ 2 - ‖x‖ ^ 2 / (32 * t)) * heatKernel (4 * t) x := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht1 : 0 < t + 1 := by positivity
  have ht4 : 0 < 4 * t := by positivity
  have hh0 : 0 < h := by rw [hh]; positivity
  have hθsq : 1 ≤ θ ^ 2 := one_le_pow₀ hθ
  have hθle : θ ≤ θ ^ 2 := le_self_pow₀ hθ (by decide)
  have hty : ‖y‖ ^ 2 / t ≤ 16 * h := by
    apply (div_le_iff₀ ht0).2
    rw [hh, mul_assoc, div_mul_cancel₀ _ ht0.ne']
    nlinarith only [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hlinear : h * θ * (1 + ‖x‖ / r) ≤ 9 * h * θ ^ 2 + ‖x‖ ^ 2 / (32 * t) := by
    have hs := sq_nonneg (‖x‖ / r - 16 * θ)
    have hscale : h * (‖x‖ / r) ^ 2 = ‖x‖ ^ 2 / t := by rw [hh]; field_simp
    rw [show ‖x‖ ^ 2 / (32 * t) = (‖x‖ ^ 2 / t) / 32 by ring, ← hscale]
    nlinarith only [mul_nonneg hh0.le hs, mul_le_mul_of_nonneg_left hθle hh0.le]
  have hxy := sq_norm_sub_bounds x y
  rw [← norm_neg (x - y), neg_sub] at hxy
  have hdiv_lower :
      ‖y - x‖ ^ 2 / (2 * (t + 1)) ≤ 3 * ‖x‖ ^ 2 / 8 + 3 / 2 * (‖y‖ ^ 2 / t) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (t + 1))).2
    have htxy : t * (‖y‖ ^ 2 / t) = ‖y‖ ^ 2 := by field_simp
    nlinarith only [hxy.2, htxy, mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr ht),
      show 0 ≤ ‖y‖ ^ 2 / t by positivity]
  have hdiv_upper :
      3 * (‖x‖ ^ 2 / t) / 16 - 3 / 2 * (‖y‖ ^ 2 / t) ≤ ‖y - x‖ ^ 2 / (2 * (t + 1)) := by
    have hXY := div_le_div_of_nonneg_right hxy.1 ht0.le
    rw [sub_div, mul_div_assoc, mul_div_assoc] at hXY
    have hleft : ‖y - x‖ ^ 2 / (4 * t) ≤ ‖y - x‖ ^ 2 / (2 * (t + 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have he : ‖y - x‖ ^ 2 / (4 * t) = (‖y - x‖ ^ 2 / t) / 4 := by ring
    rw [he] at hleft
    linarith only [hXY, hleft, show 0 ≤ ‖y‖ ^ 2 / t by positivity]
  have hlogLower : Real.log (2 * Real.pi * (t + 1)) - Real.log (2 * Real.pi * 1) ≤ K * h := by
    rw [Real.log_mul (by positivity : 2 * Real.pi ≠ 0) ht1.ne', mul_one]
    linarith only [hlog]
  have hlogUpper : Real.log (2 * Real.pi * (4 * t)) - Real.log (2 * Real.pi * (t + 1)) ≤ 3 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    have he : (2 * Real.pi * (4 * t)) / (2 * Real.pi * (t + 1)) = (4 * t) / (t + 1) := by
      field_simp [Real.pi_ne_zero]
    rw [he]
    have hratio : (4 * t) / (t + 1) ≤ 4 := (div_le_iff₀ ht1).2 (by linarith)
    linarith only [hratio]
  have hscale : h ≤ h * θ ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hθsq hh0.le
  have hscaleK := mul_le_mul_of_nonneg_left hscale hK
  have hxt : ‖x‖ ^ 2 / t ≤ ‖x‖ ^ 2 := (div_le_iff₀ ht0).2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (sq_nonneg ‖x‖))
  have hupper_pos : 0 ≤ ‖x‖ ^ 2 / t := by positivity
  have hfloor :
      3 ≤ 3 * (h * θ ^ 2) := by linarith only [hh1, hscale]
  constructor
  · rw [← Real.log_le_log_iff
      (mul_pos (Real.exp_pos _) (kernel_pos (by norm_num : (0 : ℝ) < 1) x))
      (mul_pos (kernel_pos ht1 _) (Real.exp_pos _))]
    rw [Real.log_mul (Real.exp_ne_zero _) (kernel_pos (by norm_num) _).ne',
      Real.log_mul (kernel_pos ht1 _).ne' (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, KPZ.log_heatKernel (by norm_num : (0 : ℝ) < 1),
        KPZ.log_heatKernel ht1]
    have hl := (abs_le.mp hu).1
    have hxc : ‖x‖ ^ 2 / (32 * t) = (‖x‖ ^ 2 / t) / 32 := by ring
    rw [hxc] at hlinear
    simp only [mul_one] at hlogLower ⊢
    have hub : -(9 * (h * θ ^ 2) + (‖x‖ ^ 2 / t) / 32) ≤ u := by
      linarith only [hl, hlinear]
    have hgauss : ‖y - x‖ ^ 2 / (2 * (t + 1)) - u ≤ ‖x‖ ^ 2 / 2 + 33 * (h * θ ^ 2) := by
      linarith only [hub, hdiv_lower, hty, hscale, hxt, hupper_pos]
    have hc : (K + 100) * h * θ ^ 2 = K * (h * θ ^ 2) + 100 * (h * θ ^ 2) := by ring
    rw [show -(K + 100) * h * θ ^ 2 = -((K + 100) * h * θ ^ 2) by ring, hc]
    linarith only [hgauss, hlogLower, hscaleK, show 0 ≤ h * θ ^ 2 by positivity]
  · rw [← Real.log_le_log_iff (mul_pos (kernel_pos ht1 _) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (kernel_pos ht4 _))]
    rw [Real.log_mul (kernel_pos ht1 _).ne' (Real.exp_ne_zero _),
      Real.log_mul (Real.exp_ne_zero _) (kernel_pos ht4 _).ne',
      Real.log_exp, Real.log_exp, KPZ.log_heatKernel ht1, KPZ.log_heatKernel ht4]
    have he₁ : ‖x‖ ^ 2 / (32 * t) = (‖x‖ ^ 2 / t) / 32 := by ring
    have he₂ : ‖x‖ ^ 2 / (2 * (4 * t)) = (‖x‖ ^ 2 / t) / 8 := by ring
    rw [he₁, he₂]
    rw [he₁] at hlinear
    nlinarith only [(abs_le.mp hu).2, hlinear, hdiv_upper, hty, hlogUpper, hscale, hfloor]

/-- The shift of the free kernel on the common localization disk
(Step 4 of the proof of Lemma 8.11). -/
public theorem log_kernel_shift {t r h ρ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hh : h = r ^ 2 / t) {x y : Plane} (hx : ‖x‖ ≤ ρ * r) (hy : ‖y‖ ≤ 4 * r) :
    |Real.log (heatKernel (t + 1) (y - x)) - Real.log (heatKernel (t + 1) x)| ≤
      8 * h * (1 + ρ) := by
  have ht1 : 0 < t + 1 := by positivity
  have hρ : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((norm_nonneg x).trans hx) hr
  have h1 : ‖y - x‖ ≤ ‖x‖ + ‖y‖ := (norm_sub_le y x).trans_eq (add_comm _ _)
  have h2 : ‖x‖ ≤ ‖y - x‖ + ‖y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le y (y - x) |>.trans_eq (add_comm _ _)
  have hdiff : |‖y - x‖ - ‖x‖| ≤ ‖y‖ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : ‖y - x‖ + ‖x‖ ≤ (2 * ρ + 4) * r := by linarith
  rw [KPZ.log_heatKernel ht1, KPZ.log_heatKernel ht1]
  rw [show -Real.log (2 * Real.pi * (t + 1)) - ‖y - x‖ ^ 2 / (2 * (t + 1)) -
        (-Real.log (2 * Real.pi * (t + 1)) - ‖x‖ ^ 2 / (2 * (t + 1))) =
      -((‖y - x‖ - ‖x‖) * (‖y - x‖ + ‖x‖)) / (2 * (t + 1)) by ring]
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y - x‖ + ‖x‖),
    abs_of_pos (by positivity : 0 < 2 * (t + 1))]
  calc
    _ ≤ (4 * r * ((2 * ρ + 4) * r)) / (2 * (t + 1)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (hdiff.trans hy) hsum (by positivity) (by positivity)) (by positivity)
    _ ≤ (4 * r * ((2 * ρ + 4) * r)) / (2 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ _ := by
      rw [hh]
      apply (le_of_mul_le_mul_right · ht)
      calc
        (4 * r * ((2 * ρ + 4) * r)) / (2 * t) * t =
            (4 * ρ + 8) * r ^ 2 := by field_simp; ring
        _ ≤ 8 * (r ^ 2 / t) * (1 + ρ) * t := by
          have he : 8 * (r ^ 2 / t) * (1 + ρ) * t = 8 * (1 + ρ) * r ^ 2 := by
            field_simp
          rw [he]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end KPZ.BoundedInputProof
