module

public import SigmaModel.Proofs.Tools.Chain.Scales

/-! Scalar thresholds for the cutoff radius of PinVerticalBounds, L4610–L4613. -/

public section

namespace SigmaModel.PinVerticalProof

open Filter

theorem transport_scales (L : ℕ) (K : ℝ) (hK : 9 ≤ K) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      16 ≤ Real.log b ∧ (L : ℝ) ≤ Real.log b ^ 6 ∧
      2 * (L : ℝ) ≤ Real.log b ^ 14 ∧
      Real.log b ^ 45 ≤ Real.sqrt b ∧ spinNoise b ≤ 1 ∧
      3 * K * spinNoise b * Real.log b ^ 7 ≤ 1/4 := by
  have hk : 0 < K := by linarith
  let ε := min (1 : ℝ) (1 / (12 * K))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((Tools.eventually_noise_log_pow_small 45 he).and
      (Real.tendsto_log_atTop.eventually_ge_atTop (max 16 (2 * (L : ℝ)))))
  refine ⟨max B (Real.exp 1 + 1), (by linarith : Real.exp 1 < Real.exp 1 + 1).trans_le
    (le_max_right _ _), ?_⟩
  intro b hb
  obtain ⟨⟨hs, hsmall⟩, hlog⟩ := hB b ((le_max_left _ _).trans hb)
  have hbpos : 0 < b := (Real.exp_pos 1).trans_le
    ((by linarith : Real.exp 1 ≤ Real.exp 1 + 1).trans ((le_max_right _ _).trans hb))
  have hroot := Real.sqrt_pos.mpr hbpos
  have hnoise : 0 < spinNoise b := inv_pos.mpr hroot
  have hL := (le_max_right _ _).trans hlog
  have h45 : Real.log b ^ 45 ≤ Real.sqrt b := by
    have hh := hsmall.trans (min_le_left _ _)
    rw [spinNoise, ← div_eq_inv_mul, div_le_iff₀ hroot, one_mul] at hh
    exact hh
  have hg : spinNoise b ≤ 1 := by
    refine (le_mul_of_one_le_right hnoise.le (one_le_pow₀ hs (n := 45))).trans ?_
    exact hsmall.trans (min_le_left _ _)
  have hcap : 3 * K * spinNoise b * Real.log b ^ 7 ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 7 ≤ 45)) hnoise.le
    have hh := h.trans (hsmall.trans (min_le_right _ _))
    calc
      _ = (3 * K) * (spinNoise b * Real.log b ^ 7) := by ring
      _ ≤ (3 * K) * (1 / (12 * K)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp; norm_num
  refine ⟨(le_max_left _ _).trans hlog, ?_, ?_, h45, hg, hcap⟩
  · exact (by linarith : (L : ℝ) ≤ Real.log b).trans (le_self_pow₀ hs (by decide : 6 ≠ 0))
  · exact hL.trans (le_self_pow₀ hs (by decide : 14 ≠ 0))

end SigmaModel.PinVerticalProof
