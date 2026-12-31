module

public import Phi44Eps.Proofs.Foundations.HeatLine.Fourier
public import Phi44Eps.Proofs.Foundations.HeatLine.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Comparing the lattice and Gaussian heat symbols on a shifted contour

These estimates supply the pointwise local limit bound of paper lines 3652 and 3862.
-/

open Complex MeasureTheory Set

namespace Phi44Eps.Proofs.LocalLimit

open HeatLine

private theorem norm_cos_remainder (z : ℂ) :
    ‖2 * (1 - Complex.cos z) - z ^ 2‖ ≤ 2 * (‖z‖ ^ 4 * Real.exp ‖z‖) := by
  let w : ℂ := z * I
  let P (v : ℂ) := ∑ m ∈ Finset.range 4, v ^ m / (m.factorial : ℂ)
  have hw : w ^ 2 = -z ^ 2 := by dsimp [w]; rw [mul_pow, I_sq]; ring
  have hp : P w + P (-w) = 2 - z ^ 2 := by
    simp [P, Finset.sum_range_succ, Nat.factorial]
    linear_combination hw
  have hc : 2 * (1 - Complex.cos z) - z ^ 2 =
      -((cexp w - P w) + (cexp (-w) - P (-w))) := by
    rw [Complex.cos, ← show w = z * I from rfl, show -z * I = -w by simp [w]]
    linear_combination -hp
  have h₁ := Complex.norm_exp_sub_sum_le_norm_mul_exp w 4
  have h₂ := Complex.norm_exp_sub_sum_le_norm_mul_exp (-w) 4
  have hn : ‖w‖ = ‖z‖ := by simp [w]
  change ‖cexp w - P w‖ ≤ _ at h₁
  change ‖cexp (-w) - P (-w)‖ ≤ _ at h₂
  rw [hn] at h₁
  rw [norm_neg, hn] at h₂
  rw [hc, norm_neg, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem norm_cexp_sub_le {u v : ℂ} {M : ℝ} (hu : u.re ≤ M) (hv : v.re ≤ M) :
    ‖cexp u - cexp v‖ ≤ Real.exp M * ‖u - v‖ := by
  let f (s : ℝ) := cexp ((s : ℂ) * (u - v) + v)
  have hd (s : ℝ) : HasDerivAt f (cexp ((s : ℂ) * (u - v) + v) * (u - v)) s :=
    by simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (u - v)).add_const v).cexp
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (hd s).hasDerivWithinAt)
    (C := Real.exp M * ‖u - v‖) (fun s hs => by
      rw [norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
      nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hu),
        mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hv)])
  simpa [f] using h

private theorem cosh_shift (r τ : ℝ) (hr : 1 ≤ r) (hτ : |τ| = r⁻¹) :
    2 * r ^ 2 * (Real.cosh τ - 1) ≤ 2 := by
  have hr0 : 0 < r := by linarith
  have ha : |τ| ≤ 1 := by rw [hτ]; exact inv_le_one_of_one_le₀ hr
  have hτ2 : r ^ 2 * τ ^ 2 = 1 := by
    rw [← sq_abs τ, hτ, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
  have hle : Real.cosh τ - 1 ≤ τ ^ 2 := by
    have hh := Real.cosh_le_exp_half_sq τ
    have hb : |τ ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [sq_abs τ, ha, abs_nonneg τ]
    have he := Real.abs_exp_sub_one_le hb
    rw [abs_of_nonneg (by positivity : 0 ≤ τ ^ 2 / 2)] at he
    linarith only [hh, he, le_abs_self (Real.exp (τ ^ 2 / 2) - 1)]
  calc 2 * r ^ 2 * (Real.cosh τ - 1) ≤ 2 * r ^ 2 * τ ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 := by rw [mul_assoc, hτ2, mul_one]

private theorem shifted_symbol_re_le {r τ θ : ℝ} (hr : 1 ≤ r) (hτ : |τ| = r⁻¹)
    (hθ : |θ| ≤ Real.pi) :
    (-(2 * (r ^ 2 : ℝ) * (1 - Complex.cos ((θ : ℂ) + τ * I)))).re ≤
      2 - 4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2 := by
  have hre : (-(2 * (r ^ 2 : ℝ) * (1 - Complex.cos ((θ : ℂ) + τ * I)))).re =
      -(2 * r ^ 2 * (1 - Real.cos θ * Real.cosh τ)) := by
    rw [Complex.cos_add_mul_I]
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp [← Complex.ofReal_pow]
  rw [hre]
  have hp := Real.cos_le_one θ
  have hq := Real.one_le_cosh τ
  have hx : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
    linarith only [Real.cos_le_one_sub_mul_cos_sq hθ]
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * r ^ 2)
  have h₂ := mul_nonneg (show 0 ≤ 2 * r ^ 2 by positivity)
    (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))
  have h₃ : 2 * r ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) = 4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2 := by ring
  rw [h₃] at h₁
  calc -(2 * r ^ 2 * (1 - Real.cos θ * Real.cosh τ)) =
      2 * r ^ 2 * (Real.cosh τ - 1) - 2 * r ^ 2 * (1 - Real.cos θ) -
        2 * r ^ 2 * ((1 - Real.cos θ) * (Real.cosh τ - 1)) := by ring
    _ ≤ _ := by linarith only [h₁, h₂, cosh_shift r τ hr hτ]

/-- The shifted Gaussian exponent has real part 1 minus the squared scaled frequency. -/
public theorem shifted_gaussian_re {r τ θ : ℝ} (hr : 0 < r) (hτ : |τ| = r⁻¹) :
    (-(r ^ 2 : ℝ) * ((θ : ℂ) + τ * I) ^ 2).re = 1 - r ^ 2 * θ ^ 2 := by
  have hτ2 : r ^ 2 * τ ^ 2 = 1 := by
    rw [← sq_abs τ, hτ, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  push_cast
  simp only [pow_two, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im,
    add_re, add_im]
  ring_nf at hτ2 ⊢
  linarith only [hτ2]

public theorem gaussian_rate_le (r θ : ℝ) :
    4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2 ≤ r ^ 2 * θ ^ 2 := by
  have h : 4 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r ^ 2 * θ ^ 2) using 1 <;> ring

/-- On the shifted interval the symbol error is bounded by an integrable Gaussian. -/
public theorem norm_shifted_symbol_sub {r τ θ : ℝ} (hr : 1 ≤ r) (hτ : |τ| = r⁻¹) (hθ : |θ| ≤ Real.pi) :
    ‖lineSymbol (r ^ 2) ((θ : ℂ) + τ * I) -
        cexp (-(r ^ 2 : ℝ) * ((θ : ℂ) + τ * I) ^ 2)‖ ≤
      (2 * Real.exp (Real.pi + 3) * powConst 4 1 * r⁻¹ ^ 2) *
        Real.exp (-(2 * r ^ 2 / Real.pi ^ 2 * θ ^ 2)) := by
  have hr0 : 0 < r := by linarith
  let z : ℂ := (θ : ℂ) + τ * I
  have hz : ‖z‖ ≤ |θ| + |τ| := by
    exact (norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])
  have ha : |τ| ≤ 1 := by rw [hτ]; exact inv_le_one_of_one_le₀ hr
  have hzπ : ‖z‖ ≤ Real.pi + 1 := hz.trans (add_le_add hθ ha)
  have hz' : ‖z‖ ≤ r⁻¹ * (r * |θ| + 1) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul, mul_one, ← hτ]
    exact hz
  have hrem : ‖-(2 * (r ^ 2 : ℝ) * (1 - Complex.cos z)) - (-(r ^ 2 : ℝ) * z ^ 2)‖ ≤
      2 * Real.exp (Real.pi + 1) * r⁻¹ ^ 2 * (r * |θ| + 1) ^ 4 := by
    rw [show -(2 * (r ^ 2 : ℝ) * (1 - Complex.cos z)) - (-(r ^ 2 : ℝ) * z ^ 2) =
      -(r ^ 2 : ℝ) * (2 * (1 - Complex.cos z) - z ^ 2) by ring, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    calc r ^ 2 * ‖2 * (1 - Complex.cos z) - z ^ 2‖
        ≤ r ^ 2 * (2 * ((r⁻¹ * (r * |θ| + 1)) ^ 4 * Real.exp (Real.pi + 1))) := by
          refine mul_le_mul_of_nonneg_left ((norm_cos_remainder z).trans ?_) (sq_nonneg r)
          gcongr
      _ = _ := by field_simp
  have hg : (-(r ^ 2 : ℝ) * z ^ 2).re ≤ 2 - 4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2 := by
    rw [shifted_gaussian_re hr0 hτ]
    linarith only [gaussian_rate_le r θ]
  have hpow := pow_mul_gaussian_le 4 (a := 1) (t := r ^ 2) zero_le_one (sq_nonneg r) θ
  rw [Real.sqrt_sq hr0.le] at hpow
  unfold lineSymbol
  calc _ ≤ Real.exp (2 - 4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2) *
      (2 * Real.exp (Real.pi + 1) * r⁻¹ ^ 2 * (r * |θ| + 1) ^ 4) :=
      (norm_cexp_sub_le (shifted_symbol_re_le hr hτ hθ) hg).trans
        (mul_le_mul_of_nonneg_left hrem (Real.exp_pos _).le)
    _ = (2 * Real.exp (Real.pi + 3) * r⁻¹ ^ 2) *
        ((r * |θ| + 1) ^ 4 * Real.exp (-(4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2))) := by
      rw [sub_eq_add_neg, Real.exp_add 2,
        show Real.pi + 3 = 2 + (Real.pi + 1) by ring, Real.exp_add 2]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * Real.exp (Real.pi + 3) * r⁻¹ ^ 2 by positivity)

end Phi44Eps.Proofs.LocalLimit
