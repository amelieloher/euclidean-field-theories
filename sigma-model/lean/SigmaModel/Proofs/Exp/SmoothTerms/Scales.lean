module

public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales

/-! The elementary scale comparisons needed by SmoothTerms (L1016–L1020, L1648). -/

public section

namespace SigmaModel.ExpSmoothTerms

/-- Comparison of the two consecutive load scales when the remaining strength is large. -/
theorem stepM_bounds {n L k : ℕ} {H : ℝ}
    (hγ : 0 ≤ stiffGamma n L) (hk : 1 ≤ k)
    (hH : max (Real.exp 4) (stiffGamma n L) ≤ H) :
    1 ≤ stepM n L H (k - 1) ∧
      stepM n L H (k - 1) ≤ stepM n L H k ∧
      stepM n L H k ≤ 2 * stepM n L H (k - 1) := by
  let a := stepH n L H (k - 1)
  let b := stepH n L H k
  have haH : H ≤ a := le_add_of_nonneg_right (by positivity)
  have haexp : Real.exp 4 ≤ a := (le_max_left _ _).trans (hH.trans haH)
  have ha : 0 < a := (Real.exp_pos _).trans_le haexp
  have haLog : 4 ≤ Real.log a := by
    simpa using Real.log_le_log (Real.exp_pos 4) haexp
  have he : b = a + stiffGamma n L := by
    have hk' : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      exact_mod_cast Nat.sub_add_cancel hk
    dsimp [a, b, stepH]
    nth_rw 1 [← hk']
    ring
  have hab : a ≤ b := by linarith
  have hb : b ≤ 2 * a := by linarith [(le_max_right (Real.exp 4) _).trans (hH.trans haH)]
  have hlogab := Real.log_le_log ha hab
  have hlogb := Real.log_le_log (ha.trans_le hab) hb
  rw [Real.log_mul (by norm_num) ha.ne'] at hlogb
  have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlogsq : Real.log b ^ 2 ≤ 2 * Real.log a ^ 2 := by
    have hle : Real.log b ≤ (5 / 4 : ℝ) * Real.log a := by linarith
    have hnon : 0 ≤ Real.log b := by linarith
    have hp := pow_le_pow_left₀ hnon hle 2
    nlinarith [sq_nonneg (Real.log a)]
  have hceil : Real.log a ^ 2 ≤ (stepM n L H (k - 1) : ℝ) := Nat.le_ceil _
  constructor
  · by_contra! h
    have hz : stepM n L H (k - 1) = 0 := by omega
    rw [hz, Nat.cast_zero] at hceil
    nlinarith
  constructor
  · apply Nat.ceil_mono
    exact pow_le_pow_left₀ (by linarith) hlogab 2
  · apply Nat.ceil_le.mpr
    push_cast
    linarith

/-- Positivity of the logarithmic and chord scales in the same range of strengths. -/
theorem stepP_stepU_pos {n L k : ℕ} {H P : ℝ}
    (hγ : 0 ≤ stiffGamma n L) (hH : Real.exp 4 ≤ H) :
    0 < stepP n L H P k ∧ 0 < stepU n L H P k := by
  have hH' : Real.exp 4 ≤ stepH n L H k := hH.trans
    (le_add_of_nonneg_right (by positivity))
  have hpos : 0 < stepH n L H k := (Real.exp_pos _).trans_le hH'
  have hlog : 4 ≤ Real.log (stepH n L H k) := by
    simpa using Real.log_le_log (Real.exp_pos 4) hH'
  have hp : 0 < stepP n L H P k := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨hp, div_pos hp (Real.sqrt_pos.2 hpos)⟩

end SigmaModel.ExpSmoothTerms
