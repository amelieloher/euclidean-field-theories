module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The clipped logarithm and its squared error, Step 4 of the proof of Lemma 9.22. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

/-- The lower-clipped log mass, including a zero confined mass. -/
public noncomputable def clippedLog (B γ : ℝ) (L : ℝ≥0∞) : ℝ :=
  if L = 0 then -B else max (Real.log L.toReal - γ) (-B)

public theorem measurable_clippedLog (B γ : ℝ) : Measurable (clippedLog B γ) := by
  apply Measurable.ite (measurableSet_singleton (0 : ℝ≥0∞)) measurable_const
  exact ((Real.measurable_log.comp ENNReal.measurable_toReal).sub_const γ).max measurable_const

private theorem clipped_interval {B γ : ℝ} {L T : ℝ≥0∞} (hLT : L ≤ T)
    (hT : T ≠ ⊤) :
    (-B ≤ clippedLog B γ L) ∧ clippedLog B γ L ≤ max (Real.log T.toReal - γ) (-B) := by
  by_cases hL : L = 0
  · simp only [clippedLog, ite_eq_left hL, le_refl, true_and, le_max_right]
  · have hlog := Real.log_le_log (ENNReal.toReal_pos hL (ne_of_lt (hLT.trans_lt hT.lt_top)))
      (ENNReal.toReal_mono hT hLT)
    rw [clippedLog, ite_eq_right hL]
    exact ⟨le_max_right _ _, max_le_max_right _ (sub_le_sub_right hlog _)⟩

public theorem clipped_abs {B γ : ℝ} (hB : 0 ≤ B) {L T : ℝ≥0∞} (hLT : L ≤ T)
    (hT : T ≠ ⊤) :
    |clippedLog B γ L| ≤ |Real.log T.toReal - γ| + B := by
  obtain ⟨hl, hu⟩ := clipped_interval hLT hT (B := B) (γ := γ)
  refine abs_le.2 ⟨by linarith only [hl, abs_nonneg (Real.log T.toReal - γ)], hu.trans ?_⟩
  apply max_le
  · linarith only [le_abs_self (Real.log T.toReal - γ), hB]
  · linarith only [abs_nonneg (Real.log T.toReal - γ), hB]

private theorem clip_small_error {B γ : ℝ} {L T : ℝ≥0∞} (hLT : L ≤ T)
    (hT₀ : T ≠ 0) (hT : T ≠ ⊤) (hhalf : (1 / 2 : ℝ≥0∞) ≤ L / T)
    (hV : -B ≤ Real.log T.toReal - γ) :
    (Real.log T.toReal - γ - clippedLog B γ L) ^ 2 ≤ 1 := by
  have hL₀ : L ≠ 0 := by
    intro he
    rw [he, ENNReal.zero_div] at hhalf
    exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1 / 2)) hhalf
  have hL : L ≠ ⊤ := ne_of_lt (hLT.trans_lt hT.lt_top)
  have he := ENNReal.toReal_mono (ENNReal.div_ne_top hL hT₀) hhalf
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at he
  have hlog := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ)) he
  rw [Real.log_div (ENNReal.toReal_pos hL₀ hL).ne' (ENNReal.toReal_pos hT₀ hT).ne',
    one_div, Real.log_inv] at hlog
  have hu := (clipped_interval hLT hT (B := B) (γ := γ)).2
  rw [max_eq_left hV] at hu
  have hl : Real.log T.toReal - γ - 1 ≤ clippedLog B γ L := by
    rw [clippedLog, ite_eq_right hL₀]
    exact (by linarith only [hlog, Real.log_two_lt_d9] :
      Real.log T.toReal - γ - 1 ≤ Real.log L.toReal - γ).trans (le_max_left _ _)
  nlinarith only [hu, hl, mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 1 - (Real.log T.toReal - γ - clippedLog B γ L) by linarith only [hl])]

/-- A deterministic squared-error estimate with the exceptional event
explicit. Splitting at the clipping level also bounds the fourth-moment term. -/
public theorem clipped_sq_error {B γ : ℝ} (hB : 0 < B) {L T : ℝ≥0∞}
    (hLT : L ≤ T) (hT₀ : T ≠ 0) (hT : T ≠ ⊤) :
    let V := Real.log T.toReal - γ
    (V - clippedLog B γ L) ^ 2 ≤
      1 + 4 * V ^ 4 / B ^ 2 + if L / T < 1 / 2 then 4 * B ^ 2 else 0 := by
  dsimp only
  let V := Real.log T.toReal - γ
  have hi := clipped_interval hLT hT (B := B) (γ := γ)
  change -B ≤ clippedLog B γ L ∧ clippedLog B γ L ≤ max V (-B) at hi
  by_cases hV : |V| ≤ B
  · have hvl := (abs_le.mp hV).1
    have hu := hi.2.trans (max_le (abs_le.mp hV).2 (by linarith only [hB]))
    by_cases hhalf : L / T < 1 / 2
    · rw [ite_eq_left hhalf]
      have hdiff : |V - clippedLog B γ L| ≤ 2 * B :=
        abs_le.2 ⟨by linarith only [hu, hvl], by linarith only [hi.1, (abs_le.mp hV).2]⟩
      have hh := sq_le_sq' (neg_le_of_abs_le hdiff) (le_of_abs_le hdiff)
      have hd : 0 ≤ 4 * V ^ 4 / B ^ 2 := by positivity
      nlinarith only [hh, hd]
    · rw [ite_eq_right hhalf, add_zero]
      exact (clip_small_error hLT hT₀ hT (le_of_not_gt hhalf) hvl).trans
        (le_add_of_nonneg_right (by positivity))
  · have hlarge := lt_of_not_ge hV
    have hdiff : |V - clippedLog B γ L| ≤ 2 * |V| := by
      have hlow : -|V| ≤ clippedLog B γ L := by linarith only [hi.1, hlarge]
      have hu : clippedLog B γ L ≤ |V| := hi.2.trans
        (max_le (le_abs_self _) (by linarith only [hB, abs_nonneg V]))
      exact abs_le.2 ⟨by linarith only [hu, neg_abs_le V], by linarith only [hlow, le_abs_self V]⟩
    have hdiff' := sq_le_sq' (neg_le_of_abs_le hdiff) (le_of_abs_le hdiff)
    have hsq := sq_le_sq' (by linarith only [hB, abs_nonneg V] : -|V| ≤ B) hlarge.le
    rw [sq_abs] at hsq
    have hr : 4 * V ^ 2 ≤ 4 * V ^ 4 / B ^ 2 := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ V ^ 2 by positivity)]
    have he : 0 ≤ (if L / T < 1 / 2 then 4 * B ^ 2 else 0) := by split <;> positivity
    rw [mul_pow, sq_abs] at hdiff'
    nlinarith only [hdiff', hr, he]

end KPZ.IntervalLocal
