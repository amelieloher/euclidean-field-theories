module

public import SigmaModel.Statements.Loc.Bonds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform cutoff bounds for `LocRoughMoment` (L2789–L2797). -/

public section

namespace SigmaModel.LocRough

open Filter

private theorem log_rpow_eventually_le (d : ℝ) : ∀ᶠ x : ℝ in atTop, Real.log x ^ d ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop d (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa [Real.rpow_one, Real.norm_of_nonneg (zero_le_one.trans h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h1) _)] using hx

theorem rough_scales (P D : ℝ) (hP : 0 ≤ P) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n L : ℕ} (s : StepScales n) (i : ℕ) (b : ℝ),
      LocScaleRange n L P D s i b → b₀ ≤ b →
      1 ≤ Real.log b ∧ 1 ≤ b ∧ (2 * b)⁻¹ ≤ s.u i ∧
        s.u i ≤ 1 ∧ b * s.u i ^ 4 ≤ 2 ∧ s.δ i ≤ 1 ∧ s.ω i ≤ 1 := by
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp
    ((log_rpow_eventually_le (P * 4)).and (log_rpow_eventually_le D))
  let b₀ := 2 * max (Real.exp 1) H₀
  have he := Real.one_lt_exp_iff.mpr zero_lt_one
  have h₀ : 1 < b₀ := by
    have := le_max_left (Real.exp 1) H₀
    dsimp [b₀]
    linarith
  refine ⟨b₀, h₀, ?_⟩
  intro n L s i b hs hb
  let H := s.h i
  obtain ⟨_, hsP, hsD, _, _, hl, hr⟩ := hs
  change H / 2 ≤ b at hl
  change b ≤ 2 * H at hr
  have hm : max (Real.exp 1) H₀ ≤ H := by dsimp [b₀] at hb; linarith
  have hHexp := (le_max_left _ _).trans hm
  have hH : 1 ≤ H := he.le.trans hHexp
  have hHpos := zero_lt_one.trans_le hH
  have hbexp : Real.exp 1 ≤ b := by
    have := le_max_left (Real.exp 1) H₀
    dsimp [b₀] at hb
    linarith
  have hb1 := he.le.trans hbexp
  have hlog : 1 ≤ Real.log H := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hHexp
  have hpl : 1 ≤ Real.log H ^ P := Real.one_le_rpow hlog hP
  have hU : s.u i = Real.log H ^ P / √H := by rw [StepScales.u, stepU, stepP, hsP]; rfl
  have hδ : s.δ i = Real.log H ^ D / H ^ 3 := by rw [StepScales.δ, stepDelta, hsD]; rfl
  obtain ⟨hp, hd⟩ := hH₀ H ((le_max_right _ _).trans hm)
  rw [Real.rpow_mul (by linarith : 0 ≤ Real.log H),
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hp
  have hsq := Real.sq_sqrt hHpos.le
  have hS : 0 < √H := Real.sqrt_pos.2 hHpos
  have hsqrt_le : √H ≤ H := by
    have hsqrt_one : 1 ≤ √H := (Real.one_le_sqrt).mpr hH
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt_one) hS.le]
  have hu₄ : s.u i ^ 4 ≤ H⁻¹ := by
    have hsqrt_four : √H ^ 4 = H ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]
    rw [hU, div_pow, inv_eq_one_div, hsqrt_four]
    apply (div_le_div_iff₀ (by positivity) hHpos).mpr
    exact (mul_le_mul_of_nonneg_right hp hHpos.le).trans_eq (by ring)
  have hlogb : 1 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hbexp
  refine ⟨hlogb, hb1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU, inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hS (hsqrt_le.trans (by linarith))).trans
      (div_le_div_of_nonneg_right hpl hS.le)
  · have hh : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH
    by_contra! h
    exact (not_lt_of_ge (hu₄.trans hh)) (by
      simpa using pow_lt_pow_left₀ h zero_le_one (by decide : 4 ≠ 0))
  · refine (mul_le_mul_of_nonneg_left hu₄ (by positivity)).trans ?_
    rwa [← div_eq_mul_inv, div_le_iff₀ hHpos]
  · rw [hδ, div_le_one (by positivity)]
    exact hd.trans (by simpa using pow_le_pow_right₀ hH (show 1 ≤ 3 by decide))
  · unfold StepScales.ω stepW
    apply Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg ?_ _))
    change 0 ≤ Real.log H ^ s.P
    exact Real.rpow_nonneg (by linarith) _

end SigmaModel.LocRough
