module

public import SigmaModel.Statements.Spin.Prediction

/-!
# Closing the prediction bounds
L3528–L3533. The full constant is chosen before the longitudinal constant.
-/

public section

namespace SigmaModel.SpinPredictionBounds

theorem induction_constants {Cc Cs H : ℝ} (hc : 0 < Cc) (hs : 0 < Cs) (hh : 0 < H) :
    ∃ C₀ C₁ T : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < T ∧
      ∀ g g' a : ℝ, 0 < g → (9 / 10) * g ≤ g' → g' ≤ 2 * g → 4 / 5 ≤ a →
        g ≤ 1 → 2 * Cs * H * g ≤ 1 →
      (C₀ / 3 * g ^ 3 + Cs * g ^ 3 + Cs * g ^ 4 * (H * g')) / a ≤ C₀ * g' ^ 3 ∧
      ((C₁ / 3 + Cc * C₀) * g ^ 4 + Cs * g ^ 4 + Cs * g ^ 4 * (H * g')) / a ≤
        C₁ * g' ^ 4 ∧
      Cc * (C₁ + C₀) + Cs ≤ T := by
  let C₀ := 6 * (Cs + 1)
  let C₁ := 6 * (Cc * C₀ + Cs + 1)
  let T := Cc * (C₁ + C₀) + Cs
  refine ⟨C₀, C₁, T, by dsimp [C₀]; positivity, by dsimp [C₁, C₀]; positivity,
    by dsimp [T, C₁, C₀]; positivity, ?_⟩
  intro g g' a hg hr hupper ha hg1 hsmall
  have ha₀ : 0 < a := by linarith
  have hg' : 0 < g' := by linarith
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁, C₀]; positivity
  have hcorr : Cs * H * g' ≤ 1 :=
    (mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ Cs * H)).trans
      (by linarith only [hsmall])
  have hcorr₄ : Cs * g ^ 4 * (H * g') ≤ g ^ 4 := by
    calc
      _ = g ^ 4 * (Cs * H * g') := by ring
      _ ≤ g ^ 4 * 1 := mul_le_mul_of_nonneg_left hcorr (by positivity)
      _ = _ := mul_one _
  -- The full source estimate can absorb one extra power of noise for g ≤ 1.
  have hga : Cs * g ^ 4 * (H * g') ≤ g ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hg1 (show 0 ≤ g ^ 3 by positivity)
    exact hcorr₄.trans (by nlinarith only [h])
  have hpow₃ := pow_le_pow_left₀ (show 0 ≤ 9 / 10 * g by positivity) hr 3
  have hpow₄ := pow_le_pow_left₀ (show 0 ≤ 9 / 10 * g by positivity) hr 4
  have h₃ : C₀ / 2 * g ^ 3 ≤ a * (C₀ * g' ^ 3) := by
    calc
      _ ≤ (4 / 5) * (C₀ * ((9 / 10) * g) ^ 3) := by
        have h : 0 ≤ C₀ * g ^ 3 := by positivity
        nlinarith only [h]
      _ ≤ (4 / 5) * (C₀ * g' ^ 3) := by gcongr
      _ ≤ _ := by gcongr
  have h₄ : C₁ / 2 * g ^ 4 ≤ a * (C₁ * g' ^ 4) := by
    calc
      _ ≤ (4 / 5) * (C₁ * ((9 / 10) * g) ^ 4) := by
        have h : 0 ≤ C₁ * g ^ 4 := by positivity
        nlinarith only [h]
      _ ≤ (4 / 5) * (C₁ * g' ^ 4) := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨(div_le_iff₀ ha₀).2 ?_, (div_le_iff₀ ha₀).2 ?_, le_rfl⟩
  · calc
      _ ≤ (C₀ / 3 + Cs + 1) * g ^ 3 := by linarith only [hga]
      _ = C₀ / 2 * g ^ 3 := by dsimp [C₀]; ring
      _ ≤ _ := by simpa [mul_comm] using h₃
  · calc
      _ ≤ (C₁ / 3 + Cc * C₀ + Cs + 1) * g ^ 4 := by linarith only [hcorr₄]
      _ = C₁ / 2 * g ^ 4 := by dsimp [C₁]; ring
      _ ≤ _ := by simpa [mul_comm] using h₄

end SigmaModel.SpinPredictionBounds
