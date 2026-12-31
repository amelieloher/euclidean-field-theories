module

public import SigmaModel.Proofs.Loc.Score.Scales

/-!
# Scalar scale bounds for the finite inverse
L3952–L3956 and L3981.
-/

public section

namespace SigmaModel.LiftInverseError

open Filter

/-- A geometric error at the squared logarithmic degree absorbs any stiffness power. -/
theorem geometric_log_eventually_le {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (M : ℝ) :
    ∀ᶠ b : ℝ in atTop, ρ ^ (⌈Real.log b ^ 2⌉₊ + 1) ≤ b ^ (-M) := by
  have hlog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ')
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
    (max 1 (M / (-Real.log ρ))), eventually_ge_atTop (1 : ℝ)] with b hb hb1
  have hs : 1 ≤ Real.log b := (le_max_left _ _).trans hb
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hM : M ≤ -Real.log ρ * Real.log b := by
    have h := (div_le_iff₀ hlog).mp ((le_max_right _ _).trans hb)
    linarith only [h, mul_comm (-Real.log ρ) (Real.log b)]
  have hn : Real.log b ^ 2 ≤ (⌈Real.log b ^ 2⌉₊ + 1 : ℕ) := by
    push_cast
    linarith only [Nat.le_ceil (Real.log b ^ 2)]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hb0]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hn hlog.le
  have h₂ := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ Real.log b)
  nlinarith only [h₁, h₂]

/-- Log powers and an excess inverse stiffness power are sufficient for any fixed order. -/
theorem iterate_scale_eventually_le (A J e : ℕ) (B M : ℝ) (hB : 0 < B)
    (hJ : (A : ℝ) + M + 1 ≤ J + 1) :
    ∀ᶠ b : ℝ in atTop,
      b ^ A * (B * b⁻¹) ^ (J + 1) * Real.log b ^ e ≤ B ^ (J + 1) * b ^ (-M) := by
  filter_upwards [LocScore.logPower_eventually_le (e : ℝ) (a := 1) zero_lt_one zero_lt_one,
    eventually_ge_atTop (1 : ℝ)] with b hb hb1
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  rw [Real.rpow_natCast, Real.rpow_one, one_mul] at hb
  calc
    _ ≤ b ^ A * (B * b⁻¹) ^ (J + 1) * b := by gcongr
    _ = B ^ (J + 1) * b ^ ((A : ℝ) - (J + 1 : ℕ) + 1) := by
      rw [Real.rpow_add hb0, Real.rpow_sub hb0, Real.rpow_one, Real.rpow_natCast,
        Real.rpow_natCast, mul_pow, inv_pow, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      gcongr
      push_cast
      linarith only [hJ]

end SigmaModel.LiftInverseError
