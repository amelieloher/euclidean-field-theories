module

public import SigmaModel.Proofs.Spin.Smoothing.Scales
public import SigmaModel.Proofs.Tools.Chain.Scales

/-! Logarithmic cutoff factors for the kinetic score, L8038–L8049. -/

public section

namespace SigmaModel.FieldKinetic

open Filter

/-- Noise absorbs every fixed patch-cardinality and derivative power. -/
theorem cutoff_noise_small (k : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, C * (1 + Real.log b) ^ k * spinNoise b ≤ 1 := by
  filter_upwards [Tools.eventually_noise_log_pow_small k
    (ε := (C * 2 ^ k)⁻¹) (by positivity)] with b hb
  have h := hb.2
  have hlog := hb.1
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hpow : (1 + Real.log b) ^ k ≤ 2 ^ k * Real.log b ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ C * (2 ^ k * Real.log b ^ k) * spinNoise b := by gcongr
    _ = (C * 2 ^ k) * (spinNoise b * Real.log b ^ k) := by ring
    _ ≤ (C * 2 ^ k) * (C * 2 ^ k)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem polynomial_cutoff_small {A C : ℝ} (hA : 0 < A) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, let σ := 1 + Real.log b
      let r := ⌈σ^6⌉₊
      (2 * (r : ℝ) + 1)^2 * (120 * A *
        (1 + (2 * (r : ℝ) + 1)^2 * (2 * r * C))^5 * spinNoise b) ≤ 1 := by
  let K := 81 * (120 * A) * (1 + 324 * C)^5
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [cutoff_noise_small 102 hK,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with b hb hlog
  intro σ r
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ
  have hr : (r : ℝ) ≤ 2 * σ^6 := by
    have h := Nat.ceil_lt_add_one (pow_nonneg hσ₀ 6)
    have h' : 1 ≤ σ^6 := one_le_pow₀ hσ
    dsimp [r]
    linarith
  have hs : (2 * (r : ℝ) + 1)^2 ≤ 81 * σ ^ 12 :=
    (pow_le_pow_left₀ (by positivity) (show 2 * (r : ℝ) + 1 ≤ 4 * r + 1 by linarith)
      2).trans (SpinSmoothing.square_card_bound hσ)
  have hW : 1 + (2 * (r : ℝ) + 1)^2 * (2 * r * C) ≤ (1 + 324 * C) * σ^18 := by
    calc
      _ ≤ 1 + (81 * σ^12) * (2 * (2 * σ^6) * C) := by gcongr
      _ ≤ σ^18 + (81 * σ^12) * (2 * (2 * σ^6) * C) := by
        gcongr
        exact one_le_pow₀ hσ
      _ = _ := by ring
  have hnoise : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  calc
    _ ≤ (81 * σ^12) * (120 * A * ((1 + 324 * C) * σ^18)^5 * spinNoise b) := by
      gcongr
    _ = K * σ^102 * spinNoise b := by
      have hidentity (s : ℝ) :
          (81 * s^12) * (120 * A * ((1 + 324 * C) * s^18)^5 * spinNoise b) =
            K * s^102 * spinNoise b := by
        dsimp only [K]
        ring
      exact hidentity σ
    _ ≤ 1 := hb

theorem remainder_cutoff_small (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, let σ := 1 + Real.log b
      (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * (C * spinNoise b ^ 5 * σ ^ d) ≤ 1 := by
  filter_upwards [cutoff_noise_small (12+d) (show 0 < 81*C by positivity),
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with b h hb hl
  intro σ
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hs : (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 ≤ 81 * σ ^ 12 :=
    (pow_le_pow_left₀ (by positivity)
      (show 2 * (⌈σ^6⌉₊ : ℝ) + 1 ≤ 4 * ⌈σ^6⌉₊ + 1 by linarith) 2).trans
        (SpinSmoothing.square_card_bound hσ)
  have hg₅ : spinNoise b ^ 5 ≤ spinNoise b := by
    simpa only [pow_one] using pow_le_pow_of_le_one hg hg₁ (show 1 ≤ 5 by decide)
  calc
    _ ≤ (81 * σ^12) * (C * spinNoise b * σ^d) := by gcongr
    _ = (81*C) * σ^(12+d) * spinNoise b := by rw [pow_add]; ring
    _ ≤ 1 := h

theorem kernel_cutoff_small {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, b * (C * Real.exp (-c * (1 + Real.log b)^5)) ≤ 1 := by
  filter_upwards [Tools.eventually_rpow_mul_exp_log_le_inv hc hC 1 0
    (p := 5) (by decide), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with b h hl hb
  simp only [Real.rpow_one, neg_zero, Real.rpow_zero] at h
  have he : Real.exp (-c * (1 + Real.log b)^5) ≤ Real.exp (-c * Real.log b^5) := by
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log b)
      (show Real.log b ≤ 1 + Real.log b by linarith) 5
    linarith [mul_le_mul_of_nonneg_left hh hc.le]
  calc
    _ ≤ b * (C * Real.exp (-c * Real.log b^5)) := by gcongr
    _ ≤ 1 := by linarith only [h]

end SigmaModel.FieldKinetic
