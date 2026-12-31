module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import KPZ.Proofs.Sec09a.NewMax.Growth

/-!
# Lemma 9.16: the elementary size bounds

From the proof of Lemma 9.16: "Since `h ≥ (s/4)^δ`, we have `log(πρ²) ≤ h` for large
`s`." Here `h ≥ (s/4)^δ` (`NewMax.rpow_le_of_ratioMax`, the proof of Lemma 9.9) and the squares
used instead of the disk have area `4D²sh`, so the statement is `log (4D²sh) ≤ h`. Also
`log (2πs) ≤ h` (the free value of the second piece) and `h` larger than any prescribed
`H` (the failure probabilities `Ce^{-h}`).
-/

public section

namespace KPZ.AfterNewMax

/-- For `s` large and `h ≥ (s/4)^δ`: `H ≤ h`, `log s ≤ h`, `log (2πs) ≤ h`, `log (4D²sh) ≤ h`. -/
theorem size_bounds {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D) (H : ℝ) :
    ∃ s₁ : ℝ, 4 ≤ s₁ ∧ ∀ s h : ℝ, s₁ ≤ s → (s / 4) ^ δ ≤ h →
      H ≤ h ∧ Real.log s ≤ h ∧ Real.log (2 * Real.pi * s) ≤ h ∧
        Real.log (4 * D ^ 2 * s * h) ≤ h := by
  set H₀ : ℝ := max H (2 * (|Real.log (16 * D ^ 2)| + |Real.log (2 * Real.pi)|) + 8) with hH₀
  have hH₀pos : 0 < H₀ := by
    have := le_max_right H (2 * (|Real.log (16 * D ^ 2)| + |Real.log (2 * Real.pi)|) + 8)
    have h1 := abs_nonneg (Real.log (16 * D ^ 2))
    have h2 := abs_nonneg (Real.log (2 * Real.pi))
    linarith
  obtain ⟨s₂, hs₂⟩ := KPZ.NewMax.eventually_log_le hδ (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨max 4 (max s₂ (4 * H₀ ^ (1 / δ))), le_max_left _ _, ?_⟩
  intro s h hs hh
  have hs2 : s₂ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hs3 : 4 * H₀ ^ (1 / δ) ≤ s :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs4 : 4 ≤ s := le_trans (le_max_left _ _) hs
  have hH₀h : H₀ ≤ h := (KPZ.NewMax.le_rpow_of_ge hδ hH₀pos.le hs3).trans hh
  have hHh : H ≤ h := le_trans (le_max_left _ _) hH₀h
  have hh2 : 2 * (|Real.log (16 * D ^ 2)| + |Real.log (2 * Real.pi)|) + 8 ≤ h :=
    le_trans (le_max_right _ _) hH₀h
  have hlogs : Real.log s ≤ h / 4 := by
    have := hs₂ s hs2
    linarith
  have hlogh : Real.log h ≤ h / 4 + Real.log 4 - 1 := by
    have h0 : 0 < h := by linarith
    have h1 := Real.log_le_sub_one_of_pos (show 0 < h / 4 by positivity)
    rw [Real.log_div h0.ne' (by norm_num)] at h1
    linarith
  have hlog4 : Real.log 4 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hs0 : 0 < s := by linarith
  have hh0 : 0 < h := by linarith
  have a1 := le_abs_self (Real.log (16 * D ^ 2))
  have a2 := le_abs_self (Real.log (2 * Real.pi))
  have a3 := abs_nonneg (Real.log (16 * D ^ 2))
  have a4 := abs_nonneg (Real.log (2 * Real.pi))
  have hlog16 : Real.log (4 * D ^ 2) ≤ Real.log (16 * D ^ 2) := by
    apply Real.log_le_log (by positivity); nlinarith [sq_nonneg D]
  refine ⟨hHh, by linarith, ?_, ?_⟩
  · rw [Real.log_mul (by positivity) hs0.ne']
    linarith
  · rw [Real.log_mul (by positivity) hh0.ne', Real.log_mul (by positivity) hs0.ne']
    linarith

end KPZ.AfterNewMax
