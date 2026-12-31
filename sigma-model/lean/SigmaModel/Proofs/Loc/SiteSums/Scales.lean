module

public import SigmaModel.Defs.Step.Prefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale bounds for the oscillation estimate at L2886–L2892. -/

public section

namespace SigmaModel.LocSiteSums

open Filter

theorem oscillation_scales (P D : ℝ) (hP : 0 ≤ P) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ {n : ℕ} (s : StepScales n) (i : ℕ) (b : ℝ),
      s.P = P → s.D = D → s.InRange i b → b₀ ≤ b →
      1 ≤ b ∧ 0 < s.u i ∧ (2 * b)⁻¹ ≤ s.u i ∧ 0 ≤ s.δ i ∧
        (s.M i : ℝ) ^ 2 * s.δ i ≤ 4 := by
  have ht (d : ℝ) : ∀ᶠ H : ℝ in atTop, Real.log H ^ d ≤ H := by
    have h := (isLittleO_log_rpow_rpow_atTop d (by norm_num : (0 : ℝ) < 1)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with H hH h1
    simpa [Real.rpow_one, Real.norm_of_nonneg (zero_le_one.trans h1),
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h1) _)] using hH
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp ((ht 4).and (ht D))
  let b₀ := 2 * max (Real.exp 1) H₀
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hb₀ : 1 < b₀ := by
    have he := le_max_left (Real.exp 1) H₀
    dsimp [b₀]
    linarith
  refine ⟨b₀, hb₀, ?_⟩
  intro n s i b hsP hsD hr hb
  let H := s.h i
  have hH : max (Real.exp 1) H₀ ≤ H := by
    have := hr.2
    dsimp [b₀] at hb
    linarith
  have h1 : 1 ≤ H := hexp.le.trans ((le_max_left _ _).trans hH)
  have hHpos : 0 < H := zero_lt_one.trans_le h1
  have hb1 := hb₀.le.trans hb
  have hlog : 1 ≤ Real.log H := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hH)
  have hP1 : 1 ≤ Real.log H ^ P := Real.one_le_rpow hlog hP
  have hU : s.u i = Real.log H ^ P / √H := by rw [StepScales.u, stepU, stepP, hsP]; rfl
  have hδ : s.δ i = Real.log H ^ D / H ^ 3 := by rw [StepScales.δ, stepDelta, hsD]; rfl
  have hM : s.M i = ⌈Real.log H ^ 2⌉₊ := rfl
  have hMle : (s.M i : ℝ) ≤ Real.log H ^ 2 + 1 := by
    rw [hM]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hH2 : H ≤ 2 * b := by
    have := hr.1
    change H / 2 ≤ b at this
    linarith
  have hsq : √H ≤ H := by
    nlinarith [Real.sq_sqrt hHpos.le, Real.sqrt_nonneg H]
  refine ⟨hb1, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    exact div_pos (zero_lt_one.trans_le hP1) (Real.sqrt_pos.2 hHpos)
  · rw [hU, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hHpos) (hsq.trans hH2) |>.trans
      (div_le_div_of_nonneg_right hP1 (Real.sqrt_nonneg _))
  · rw [hδ]
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
  · have hpow := (hH₀ H ((le_max_right _ _).trans hH)).1
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hpow
    have hD := (hH₀ H ((le_max_right _ _).trans hH)).2
    have hMsq : (s.M i : ℝ) ^ 2 ≤ 4 * H := by
      have hl : (1 : ℝ) ≤ Real.log H ^ 2 := by nlinarith
      calc
        _ ≤ (2 * Real.log H ^ 2) ^ 2 := by gcongr; linarith
        _ = 4 * Real.log H ^ 4 := by ring
        _ ≤ 4 * H := by linarith
    rw [hδ, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have hm := mul_le_mul hMsq hD (Real.rpow_nonneg (by linarith) _) (by positivity : 0 ≤ 4 * H)
    exact hm.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg H)])

end SigmaModel.LocSiteSums
