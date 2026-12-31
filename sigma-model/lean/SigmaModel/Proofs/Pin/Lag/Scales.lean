module

public import SigmaModel.Proofs.Lift.Lag.Setup
public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Proofs.Pin.Lag.MomentTools

/-! Scalar scale estimates for the short expansion and rare term of PinLagMoments
(L4668–L4676). -/

public section

open Filter
open scoped ENNReal

namespace SigmaModel.PinLag

/-- The logarithmic length of the lag absorbs three powers of the logarithm and one noise. -/
theorem lag_small {C : ℝ} (hC : 0 ≤ C) :
    ∃ T : ℝ, ∀ b ≥ T, 1 ≤ Real.log b ∧
      ((2+locLag (2*C) b : ℕ) : ℝ) * spinNoise b * Real.log b ^ 3 ≤ 1 := by
  let K := 3+2*C
  have hK : 0 < K := by dsimp [K]; linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (Tools.eventually_noise_log_pow_small 4 (inv_pos.mpr hK))
  refine ⟨T,fun b hb => ⟨(hT b hb).1,?_⟩⟩
  have hs := (hT b hb).1
  have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ ≤ K * Real.log b * spinNoise b * Real.log b ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (LiftLag.lag_length_le hC hs) hg) (by positivity)
    _ = K * (spinNoise b * Real.log b ^ 4) := by ring
    _ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left (hT b hb).2 hK.le
    _ = 1 := mul_inv_cancel₀ hK.ne'

/-- The nearby scale changes the noisy logarithmic error by at most a factor four. -/
theorem noise_log_le {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hs : 2 ≤ Real.log b) (hs' : 2 ≤ Real.log b')
    (hlo : b/2 ≤ b') (hhi : b' ≤ 2*b) :
    spinNoise b' * Real.log b' ≤ 4 * spinNoise b * Real.log b := by
  have hg := SpinPredictionBounds.noise_pos hb
  have hg' := SpinPredictionBounds.noise_pos hb'
  have hlog : Real.log b' ≤ 2 * Real.log b := by
    have h := Real.log_le_log hb' hhi
    rw [Real.log_mul (by norm_num) hb.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hnoise : spinNoise b' ≤ 2 * spinNoise b := by
    apply (sq_le_sq₀ hg'.le (by positivity)).mp
    rw [mul_pow, SpinPredictionBounds.noise_sq hb', SpinPredictionBounds.noise_sq hb]
    have h : b'⁻¹ ≤ (b/2)⁻¹ := inv_anti₀ (by positivity) hlo
    rw [inv_div, div_eq_mul_inv] at h
    nlinarith [inv_nonneg.mpr hb.le]
  calc
    _ ≤ (2 * spinNoise b) * (2 * Real.log b) :=
      mul_le_mul hnoise hlog (by linarith) (by positivity)
    _ = _ := by ring

/-- Convert the small short-lag budget into the ENNReal moment budget. -/
theorem short_budget {b C : ℝ} {m : ℕ} {H : ℝ≥0∞}
    (hC : 0 ≤ C) (hs : 1 ≤ Real.log b)
    (h : (m : ℝ) * spinNoise b * Real.log b ^ 3 ≤ 1) :
    ENNReal.ofReal (Real.log b ^ 2) * m *
      (ENNReal.ofReal (4*C*spinNoise b*Real.log b) * H) ≤ ENNReal.ofReal (4*C) * H := by
  have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_natCast, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (4*C) * ((m:ℝ) * spinNoise b * Real.log b ^ 3) := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*C)]

/-- The preliminary higher moment cancels the exceptional chord factor. -/
theorem rare_budget {A C c b B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : Real.exp (-c*Real.log b^5 + C*(1+Real.log B)^3) ≤ 1) :
    ENNReal.ofReal (A * Real.exp (-c*Real.log b^5)) *
      ENNReal.ofReal (C * Real.exp (C*(1+Real.log B)^3)) ≤ ENNReal.ofReal (A*C) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (A*C) * Real.exp (-c*Real.log b^5 + C*(1+Real.log B)^3) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h (mul_nonneg hA hC)

end SigmaModel.PinLag
