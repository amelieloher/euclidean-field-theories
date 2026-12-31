module

public import SigmaModel.Proofs.Spin.Contraction.Scales

/-!
# Adjacent strength parameters for SpinCentredContraction

L3439 and L3470. A bounded strength increment gives a bounded noise ratio
and comparable logarithmic powers.
-/

public section

namespace SigmaModel.SpinContraction

/-- The ratio of adjacent noises is bounded by two once both strengths are large. -/
theorem adjacent_noise_ratio {K : ℝ} (_hK : 0 < K) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b b' : ℝ, b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
      0 < spinNoise b ∧ 0 < spinNoise b' ∧
      spinNoise b' / spinNoise b ≤ 2 ∧ spinNoise b / spinNoise b' ≤ 2 ∧
      Real.log b' ≤ 2 * Real.log b := by
  let b₀ := max 2 (K + 1)
  have hb₀ : 1 < b₀ := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨b₀, hb₀, fun b b' hb hb' hk => ?_⟩
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  have hb'pos : 0 < b' := zero_lt_one.trans (hb₀.trans_le hb')
  have hKb : K ≤ b := (by linarith : K ≤ K + 1).trans ((le_max_right _ _).trans hb)
  have hKb' : K ≤ b' := (by linarith : K ≤ K + 1).trans ((le_max_right _ _).trans hb')
  obtain ⟨hlo, hhi⟩ := abs_le.mp hk
  have h₂ : b' ≤ 2 * b := by linarith
  have h₂' : b ≤ 2 * b' := by linarith
  have hs (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x ≤ 2 * y) :
      spinNoise y / spinNoise x ≤ 2 := by
    unfold spinNoise
    rw [inv_div_inv]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hy)).2
    have h₁ := Real.sqrt_le_sqrt (h.trans (by linarith : 2 * y ≤ 4 * y))
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at h₁
    exact h₁
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hbpos), inv_pos.mpr (Real.sqrt_pos.mpr hb'pos),
    hs b b' hbpos hb'pos h₂', hs b' b hb'pos hbpos h₂, ?_⟩
  have hb₂ : 2 ≤ b := (le_max_left _ _).trans hb
  have hsq : b' ≤ b ^ 2 := h₂.trans (by nlinarith)
  exact (Real.log_le_log hb'pos hsq).trans_eq (by rw [Real.log_pow]; norm_num)

end SigmaModel.SpinContraction
