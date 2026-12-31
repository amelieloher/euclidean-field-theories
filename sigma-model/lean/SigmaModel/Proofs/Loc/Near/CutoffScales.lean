module

public import SigmaModel.Proofs.Loc.Near.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The scale comparisons for the good set and the frozen terms of `LocDerivativeNear`
(L2976–L3008). -/

public section

open Filter

namespace SigmaModel.LocNear

private theorem log_compare {h b : ℝ} (hb : 0 < b) (hb1 : 4 ≤ Real.log b)
    (h1 : h / 2 ≤ b) (h2 : b ≤ 2 * h) :
    Real.log b / 2 ≤ Real.log h ∧ Real.log h ≤ 2 * Real.log b := by
  have hh : 0 < h := by linarith
  have hl := Real.log_le_log hb h2
  have hu := Real.log_le_log hh (show h ≤ 2 * b by linarith)
  rw [Real.log_mul (by norm_num) hh.ne'] at hl
  rw [Real.log_mul (by norm_num) hb.ne'] at hu
  have bound := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  constructor <;> linarith

theorem near_cutoff_scales {ε P : ℝ} (hε : 0 < ε) (hP : 1000 ≤ P) :
    ∀ᶠ b : ℝ in atTop,
      ∀ {n : ℕ} (s : StepScales n) (i : ℕ), s.P = P → s.InRange i b →
      1 ≤ s.M i ∧ (s.M i : ℝ) ≤ 5 * Real.log b ^ 2 ∧
      (Real.sqrt b)⁻¹ ≤ s.u i ∧ s.u i ≤ 1 ∧ 0 < s.u i ∧
      s.ω i ≤ Real.exp (-(Real.log b) ^ 100) ∧
      (Real.sqrt b)⁻¹ * Real.log b ^ 8 ≤ ε * s.u i / 2 := by
  have hlim := (isLittleO_log_rpow_rpow_atTop P (show 0 < (1 / 2 : ℝ) by norm_num)).def
    (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨H, hH⟩ := eventually_atTop.mp hlim
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (2048 / ε))
  filter_upwards [hlog, eventually_ge_atTop (max 2 (2 * H))] with b hlog hb
  intro n s i hsp hs
  let h := s.h i
  let y := Real.log h
  let z := Real.log b
  have hz : 4 ≤ z := (le_max_left _ _).trans hlog
  have hb' : 0 < b := by linarith [le_max_left (2 : ℝ) (2 * H)]
  have hh : 0 < h := by linarith [hs.2]
  obtain ⟨hyz, hzy⟩ := log_compare hb' hz hs.1 hs.2
  have hy : 2 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hM : s.M i = ⌈y ^ 2⌉₊ := rfl
  have hU : s.u i = y ^ P / Real.sqrt h := by rw [← hsp]; rfl
  have hW : s.ω i = Real.exp (-(y ^ P) ^ (1 / 4 : ℝ)) := by rw [← hsp]; rfl
  have hb2 : h ≤ b * 4 := by linarith [hs.1, hs.2]
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hroot : Real.sqrt h ≤ Real.sqrt b * 2 := by
    simpa only [Real.sqrt_mul hb'.le, hfour] using Real.sqrt_le_sqrt hb2
  have hp : 2 ≤ y ^ P := (hy.trans_eq (Real.rpow_one y).symm).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsqrt' : 0 < Real.sqrt b := Real.sqrt_pos.2 hb'
  refine ⟨?_, ?_, ?_, ?_, by rw [hU]; positivity, ?_, ?_⟩
  · rw [hM]
    exact Nat.ceil_pos.mpr (by positivity)
  · rw [hM]
    refine (Nat.ceil_lt_add_one (sq_nonneg y)).le.trans ?_
    nlinarith [mul_nonneg (show 0 ≤ 2 * z - y by linarith) (show 0 ≤ 2 * z + y by linarith)]
  · rw [hU]
    apply (le_div_iff₀ hsqrt).mpr
    exact ((inv_mul_le_iff₀ hsqrt').mpr hroot).trans hp
  · have hHh : H ≤ h := by linarith [le_max_right (2 : ℝ) (2 * H), hs.2]
    have hsmall := hH h hHh
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0 _), Real.norm_of_nonneg
      (Real.rpow_nonneg hh.le _), one_mul, ← Real.sqrt_eq_rpow] at hsmall
    rw [hU]
    exact div_le_one_of_le₀ hsmall hsqrt.le
  · rw [hW, Real.exp_le_exp, neg_le_neg_iff, ← Real.rpow_mul hy0]
    have hzy' : z ≤ y ^ 2 := by
      have hz0 : 0 ≤ z := by linarith
      nlinarith [mul_nonneg (show 0 ≤ y - z / 2 by linarith) (show 0 ≤ y + z / 2 by linarith),
        mul_nonneg hz0 (show 0 ≤ z - 4 by linarith)]
    calc
      _ ≤ (y ^ 2) ^ 100 := pow_le_pow_left₀ (by linarith) hzy' _
      _ = y ^ (200 : ℝ) := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · have hr := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ y by linarith)
      (show (9 : ℕ) ≤ P by norm_num; linarith)
    rw [Real.rpow_natCast] at hr
    have h9 := (pow_le_pow_left₀ (show 0 ≤ z / 2 by linarith) hyz 9).trans hr
    have hεz : 2048 ≤ ε * z := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlog)
    have hz8 : 0 ≤ z ^ 8 := by positivity
    have hnum : 4 * z ^ 8 ≤ ε * y ^ P := by
      have hw := mul_le_mul_of_nonneg_left h9 hε.le
      have hz9 : (z / 2) ^ 9 = z ^ 8 * z / 512 := by ring
      rw [hz9] at hw
      nlinarith [mul_le_mul_of_nonneg_right hεz hz8]
    rw [hU]
    calc
      _ = z ^ 8 / Real.sqrt b := by ring
      _ ≤ z ^ 8 * 2 / Real.sqrt h := by
        rw [div_le_div_iff₀ hsqrt' hsqrt]
        nlinarith [mul_le_mul_of_nonneg_left hroot hz8]
      _ ≤ _ := by
        rw [← mul_div_assoc, show (ε * y ^ P / Real.sqrt h / 2) =
          (ε * y ^ P / 2) / Real.sqrt h by ring, div_le_div_iff_of_pos_right hsqrt]
        linarith

theorem cover_error {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (P K : ℝ) (hP : 1 ≤ P) :
    ∀ᶠ b : ℝ in atTop, ∀ (M l : ℕ), 1 ≤ M → (M : ℝ) ≤ 5 * Real.log b ^ 2 →
      b ^ (P + 3) ≤ (l : ℝ) →
      b ^ K * (C * Real.exp (-c * l / (M : ℝ) ^ 2)) ≤ Real.exp (-b) := by
  have hpoly := (isLittleO_rpow_exp_atTop K).def (inv_pos.mpr hC)
  have hlog := log_bounded_by_strength 4 (show 0 < (1 / 25 : ℝ) by norm_num)
  filter_upwards [hlog, hpoly, eventually_ge_atTop (max 1 (2 / c))] with b hlog hpoly hb
  intro M l hM hMs hl
  have hb1 := (le_max_left _ _).trans hb
  have hb0 := zero_lt_one.trans_le hb1
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (M : ℝ) ^ 2 ≤ b := by
    have h : (M : ℝ) ^ 2 ≤ (5 * Real.log b ^ 2) ^ 2 :=
      pow_le_pow_left₀ hM0.le hMs 2
    nlinarith
  have hpow : b ^ 4 ≤ (l : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hb1 (by push_cast; linarith)).trans hl
  have hdecay : -c * l / (M : ℝ) ^ 2 ≤ -2 * b := by
    rw [neg_mul, neg_div, show -2 * b = -(2 * b) by ring, neg_le_neg_iff]
    apply (le_div_iff₀ (pow_pos hM0 _)).mpr
    have hcb := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hb)
    calc
      _ ≤ (2 * b) * b := mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ ≤ (b * c) * b ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hcb (sq_nonneg b)
        nlinarith [mul_le_mul_of_nonneg_left hb1 (sq_nonneg b)]
      _ ≤ c * (l : ℝ) := by
        have h : b ^ 3 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by decide)
        nlinarith [mul_le_mul_of_nonneg_left (h.trans hpow) hc.le]
  have hcoef : b ^ K * C ≤ Real.exp b := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hb0.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hpoly
    exact (le_mul_inv_iff₀ hC).mp (by simpa only [mul_comm] using hpoly)
  calc
    _ = b ^ K * C * Real.exp (-c * l / (M : ℝ) ^ 2) := by ring
    _ ≤ Real.exp b * Real.exp (-2 * b) :=
      mul_le_mul hcoef (Real.exp_le_exp.mpr hdecay) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem reciprocal_sqrt_le_cutoff {b u : ℝ} (hb : 1 ≤ b) (hu : (Real.sqrt b)⁻¹ ≤ u) :
    b⁻¹ ≤ u := by
  have hb0 := zero_lt_one.trans_le hb
  have hs : Real.sqrt b ≤ b := by
    nlinarith [Real.sq_sqrt hb0.le, Real.sqrt_nonneg b]
  exact (inv_anti₀ (Real.sqrt_pos.2 hb0) hs).trans hu

theorem rotation_step_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop,
      14 * Real.exp (-(Real.log b) ^ 10) ≤ ε * (Real.sqrt b)⁻¹ / 8 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop ((112 / ε) ^ 2)] with b hs hb
  have hbs : 0 < b := (by positivity : 0 < (112 / ε) ^ 2).trans_le hb
  have hroot : 112 / ε ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hb
  have ht : Real.exp (-(Real.log b) ^ 10) ≤ b⁻¹ := by
    rw [← Real.exp_log hbs, ← Real.exp_neg, Real.log_exp]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    simpa using pow_le_pow_right₀ hs (show 1 ≤ 10 by decide)
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 14)).trans ?_
  have he : 112 ≤ ε * Real.sqrt b := by
    simpa [mul_comm] using (div_le_iff₀ hε).mp hroot
  have hsqrt := Real.sqrt_pos.2 hbs
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, mul_one_div, div_div]
  apply (div_le_div_iff₀ hbs (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right he hsqrt.le, Real.sq_sqrt hbs.le]

end SigmaModel.LocNear
