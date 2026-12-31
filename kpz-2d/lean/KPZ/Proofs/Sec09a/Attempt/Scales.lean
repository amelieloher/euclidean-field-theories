module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Scale estimates for the short attachment in Lemma 9.14. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Attempt

/-- A uniform linear upper bound on the height scale suffices to enforce the lower
cutoff on the length in the short attachment lemma. -/
public theorem hatScale_linear (η : Mollifier) (Cw : ℝ) (hw₀ : 1 ≤ Cw) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
        ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t : ℝ, 2 ≤ t →
          hatGrowthSize η d v P ξ t ≤ K * t := by
  obtain ⟨C, hC, hD⟩ := deficit_bounds η Cw hw₀
  obtain ⟨_, Cp, _, hCp, hR⟩ := roughBounds η Cw hw₀
  refine ⟨1 + C + Cp 2, by linarith [hCp 2], ?_⟩
  intro Ω _ P _ ξ hξ d v hw t ht
  have ht' : 0 + 2 ≤ t := by linarith
  have hL2 := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top
    Ω P ξ hξ.toIsWhiteNoise 0 t ht' 0 0 2 (by norm_num)
  have h := (hR d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 0 t ht' 0 0).2.2 2 (by norm_num)
  norm_num at h
  have hn := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (hCp 2).le (Real.sqrt_nonneg _)))
  have hsqrt : Real.sqrt t ≤ t := (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
  unfold hatGrowthSize
  apply max_le
  · rw [KPZ.twoEndedGrowthSize_eq_lpNorm η d v ξ t hL2.aemeasurable, ← toReal_eLpNorm]
    dsimp only [meanHeight]
    nlinarith only [hn, mul_le_mul_of_nonneg_left hsqrt (hCp 2).le,
      mul_nonneg hC.le (show 0 ≤ t by linarith), ht]
  · have hpow : t ^ (3 / 5 : ℝ) ≤ t := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t by linarith)
          (show (3 / 5 : ℝ) ≤ 1 by norm_num))
    have hdef := ((hD Ω P ξ hξ d v hw).2.2.2.2.1 t ht).2
    nlinarith only [hdef, mul_le_mul_of_nonneg_left hpow hC.le,
      mul_nonneg (hCp 2).le (show 0 ≤ t by linarith), ht]

/-- Basic inequalities relating the length, the height scale and the level parameters. -/
public theorem level_bounds {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {Cw ε d v b ℓ : ℝ} {N s a : ℕ}
    (h : IsLevelBase η Cw ε P ξ d v N s a b ℓ) :
    s ≤ levelSbar s ℓ ∧ s ≤ N ∧ ℓ ≤ ε * b ∧ Real.log s ≤ ε * b := by
  obtain ⟨hε, _, _, hN, hs4, _, _, hℓ, _, _, _, _, _, hlog, hsbar, _, _⟩ := h
  have hℓ₀ : 0 < ℓ := (one_div_pos.mpr hε).trans_le hℓ
  have hss : s ≤ levelSbar s ℓ := Nat.le_floor
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (Nat.cast_nonneg (α := ℝ) s))
  have hsN : s ≤ N := by
    have := hsbar.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) N)
      (min_le_right ε (1 / 16) |>.trans (by norm_num)))
    exact_mod_cast (Nat.cast_le.mpr hss : (s : ℝ) ≤ levelSbar s ℓ).trans this
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs : (0 : ℝ) < s := by
    exact_mod_cast (by omega : 0 < s)
  have hl := Real.log_le_log hs (show (s : ℝ) ≤ N by exact_mod_cast hsN)
  exact ⟨hss, hsN, by linarith [Real.log_nonneg hn], by linarith⟩

end KPZ.Attempt
