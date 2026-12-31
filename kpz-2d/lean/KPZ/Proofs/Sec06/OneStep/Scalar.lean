module

public import KPZ.Defs.TrialOperators
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Real.Pi.Bounds

/-! Logarithmic slopes for the two branches of the trial strength in Lemma 6.6. -/

namespace KPZ.OneStep

public theorem trialStrength_slopes {α : ℕ → ℝ} (hα : 3 ≤ α 0) (hmono : StrictMono α)
    {K N : ℕ} {d scale : ℝ} (ha : 1 ≤ scale)
    (haN : scale ≤ (2 : ℝ) ^ N) :
    let D (q : ℕ) := Real.exp (-(α q * N))
    let B := (α K + 1) * (1 + N)
    0 ≤ B ∧ (∀ h < K, 0 < D h) ∧
    (∀ h < K, 2 * (d / scale) ≤ D h →
      |Real.log (D h * scale) / (2 * Real.pi)| ≤ B) ∧
    (∀ h < K, D h < 2 * (d / scale) → Real.log (1 / d) / (2 * Real.pi) ≤ B) := by
  intro D B
  have ha₀ : 0 < scale := zero_lt_one.trans_le ha
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hp₀ : 0 < 2 * Real.pi := zero_lt_one.trans_le hp
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hα₀ (j : ℕ) : 0 ≤ α j := (by norm_num : (0 : ℝ) ≤ 3).trans
    (hα.trans (hmono.monotone (Nat.zero_le j)))
  have hB : 0 ≤ B := mul_nonneg (by linarith only [hα₀ K]) (by positivity)
  have hD (j : ℕ) : 0 < D j := Real.exp_pos _
  have hlogD (j : ℕ) : Real.log (D j) = -(α j * N) := Real.log_exp _
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hloga : 0 ≤ Real.log scale := Real.log_nonneg ha
  have hlogaN : Real.log scale ≤ N := calc
    _ ≤ Real.log ((2 : ℝ) ^ N) := Real.log_le_log ha₀ haN
    _ = (N : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (N : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog₂ hN
  have hbudget (j : ℕ) (hj : j < K) : α j * N + 1 ≤ B := by
    have hm := mul_le_mul_of_nonneg_right (hmono.monotone hj.le) hN
    dsimp [B]
    nlinarith only [hm, hα₀ K, hN]
  have hNbudget : (N : ℝ) ≤ B := by
    dsimp [B]
    nlinarith only [mul_nonneg (hα₀ K) hN, hα₀ K]
  refine ⟨hB, fun j _ => hD j, ?_, ?_⟩
  · intro j hj _
    rw [abs_div, abs_of_nonneg hp₀.le, div_le_iff₀ hp₀]
    apply (show |Real.log (D j * scale)| ≤ B from ?_).trans
      (le_mul_of_one_le_right hB hp)
    rw [Real.log_mul (hD j).ne' ha₀.ne', hlogD, abs_le]
    constructor
    · linarith only [hbudget j hj, hloga]
    · linarith only [hlogaN, hNbudget, mul_nonneg (hα₀ j) hN]
  · intro j hj hbare
    have hdl : D j / 2 ≤ d := by
      have hh := (lt_div_iff₀ ha₀).1 (show D j < (2 * d) / scale by
        simpa only [mul_div_assoc] using hbare)
      have hdj := le_mul_of_one_le_right (hD j).le ha
      linarith only [hh, hdj]
    have hlog := Real.log_le_log (div_pos (hD j) (by norm_num)) hdl
    rw [Real.log_div (hD j).ne' (by norm_num), hlogD] at hlog
    rw [one_div, Real.log_inv, div_le_iff₀ hp₀]
    exact (show -Real.log d ≤ B by linarith only [hlog, hlog₂, hbudget j hj]).trans
      (le_mul_of_one_le_right hB hp)

end KPZ.OneStep
