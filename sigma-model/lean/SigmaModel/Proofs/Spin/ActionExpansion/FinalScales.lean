module

public import SigmaModel.Proofs.Spin.ActionExpansion.Scales
public import SigmaModel.Proofs.Spin.ActionExpansion.LocalRead

/-!
# Threshold for SpinActionExpansion

L3472 requires a strict interior of the cutoff so the ordinary first
derivative can be estimated throughout the stated closed chart box.
-/

public section

open Filter

namespace SigmaModel.SpinActionExpansion

theorem expansion_threshold (n : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ →
      σ ≤ 2 * (1 + Real.log b) →
      1 ≤ σ ∧ 0 < spinNoise b ∧ spinNoise b ≤ 1 ∧
      2 * spinNoise b * σ ^ 20 ≤ 1 / 64 ∧
      spinNoise b ^ 2 * ((1 + Real.sqrt n) ^ 2 * σ ^ 18) ^ 2 < δ ∧
      Real.exp (-c * σ ^ 5) ≤ spinNoise b ^ 4 ∧
      Real.sqrt n * (2 * σ ^ 18) ≤ σ ^ 20 := by
  let M : ℝ := 1 + Real.sqrt n
  have hM : 1 ≤ M := by dsimp [M]; linarith [Real.sqrt_nonneg (n : ℝ)]
  let ε := Real.sqrt δ / (2 * M ^ 2)
  have hε : 0 < ε := div_pos (Real.sqrt_pos.2 hδ) (by positivity)
  have H₁ := noise_mul_pow_eventually 20 (show 0 < (1:ℝ)/128 by norm_num)
  have H₂ := noise_mul_pow_eventually 18 hε
  have H₃ := exp_kinetic_tail_eventually hc
  have H₄ := Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.sqrt n)
  have H : ∀ᶠ b : ℝ in atTop, 1 < b ∧ ∀ σ : ℝ, 1 + Real.log b / 2 ≤ σ →
      σ ≤ 2 * (1 + Real.log b) →
      1 ≤ σ ∧ 0 < spinNoise b ∧ spinNoise b ≤ 1 ∧
      2 * spinNoise b * σ ^ 20 ≤ 1 / 64 ∧
      spinNoise b ^ 2 * (M ^ 2 * σ ^ 18) ^ 2 < δ ∧
      Real.exp (-c * σ ^ 5) ≤ spinNoise b ^ 4 ∧
      Real.sqrt n * (2 * σ ^ 18) ≤ σ ^ 20 := by
    filter_upwards [H₁,H₂,H₃,H₄,eventually_gt_atTop (1:ℝ)] with b h₁ h₂ h₃ h₄ hb
    refine ⟨hb,?_⟩
    intro σ hσ₁ hσ₂
    have hσ : 1 ≤ σ := by linarith [Real.log_nonneg hb.le]
    have hσ₀ := zero_le_one.trans hσ
    have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans hb))
    have hg₁ : spinNoise b ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb.le)
    refine ⟨hσ,hg,hg₁,?_,?_,h₃ σ hσ₁,?_⟩
    · linarith only [h₁ σ hσ₀ hσ₂]
    · have h := mul_le_mul_of_nonneg_left (h₂ σ hσ₀ hσ₂) (pow_nonneg
        (zero_le_one.trans hM) 2)
      have h' : spinNoise b * (M ^ 2 * σ ^ 18) ≤ Real.sqrt δ / 2 := by
        calc
          _ = M ^ 2 * (spinNoise b * σ ^ 18) := by ring
          _ ≤ M ^ 2 * ε := h
          _ = _ := by dsimp [ε]; field_simp
      calc
        _ = (spinNoise b * (M ^ 2 * σ ^ 18)) ^ 2 := by ring
        _ ≤ (Real.sqrt δ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h' _
        _ < δ := by nlinarith [Real.sq_sqrt hδ.le]
    · have h : 2 * Real.sqrt n ≤ σ := by linarith
      have h₂ : 2 * Real.sqrt n ≤ σ ^ 2 := h.trans (le_self_pow₀ hσ (by decide))
      rw [show (20 : ℕ) = 18 + 2 by decide, pow_add]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hσ₀ 18)]
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp H
  exact ⟨b₀,(hb₀ _ le_rfl).1,fun b σ hb => (hb₀ b hb).2 σ⟩

end SigmaModel.SpinActionExpansion
