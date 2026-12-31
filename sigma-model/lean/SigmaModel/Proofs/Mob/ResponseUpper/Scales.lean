module

public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The error comparison between the wave box and the observation level, L5682. -/

public section

namespace SigmaModel.MobResponseUpperTools

open Filter Real

theorem box_stiffness_lower {B b K : ℝ} (hb : 1 < b) (hK : 0 ≤ K)
    (hgap : |B - b| ≤ K * (1 + log b)) : B ≤ (1 + K) * b := by
  have h := (le_abs_self (B - b)).trans hgap
  have hl := log_le_sub_one_of_pos (by linarith : 0 < b)
  have hh := mul_le_mul_of_nonneg_left (show 1 + log b ≤ b by linarith) hK
  nlinarith only [h, hh]

theorem epsilon_compare {B b K : ℝ} (hB : 0 < B) (hb : 0 < b) (hK : 0 ≤ K)
    (h : B ≤ (1 + K) * b) : mobEpsilon b ≤ (1 + K) * mobEpsilon B := by
  have h₁ : 1 ≤ 1 + K := by linarith
  have hpos : 0 < 1 + K := by linarith
  have hpow : (1 + K) ^ (1 / 3 : ℝ) ≤ 1 + K := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have h₂ := rpow_le_rpow_of_nonpos hB h (by norm_num : -(1/3 : ℝ) ≤ 0)
  rw [mul_rpow hpos.le hb.le, rpow_neg hpos.le] at h₂
  change ((1 + K) ^ (1 / 3 : ℝ))⁻¹ * mobEpsilon b ≤ mobEpsilon B at h₂
  have h₃ := (div_le_iff₀ (rpow_pos_of_pos hpos (1 / 3 : ℝ))).mp
    (by simpa only [div_eq_mul_inv, mul_comm] using h₂ :
      mobEpsilon b / (1 + K) ^ (1 / 3 : ℝ) ≤ mobEpsilon B)
  exact h₃.trans (by
    rw [mul_comm (1 + K)]
    exact mul_le_mul_of_nonneg_left hpow (rpow_nonneg hB.le _))

/-- Choose a uniform stiffness threshold making the boundary strip small. -/
theorem strip_threshold {K : ℝ} (hK : 0 < K) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, 56 * (K * mobEpsilon b) ≤ 1 / 2 := by
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_le_const
      (show 0 < 1 / (112 * K) by positivity))
  refine ⟨max 1 b₀, le_max_left _ _, fun b hb => ?_⟩
  have h := hb₀ b ((le_max_right _ _).trans hb)
  have h' := (le_div_iff₀ (show 0 < 112 * K by positivity)).mp h
  unfold mobEpsilon
  nlinarith only [h']

end SigmaModel.MobResponseUpperTools
