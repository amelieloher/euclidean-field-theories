module

public import SigmaModel.Proofs.Loc.Score.Scales

/-! L3967–L3981 and L4036–L4039. Scalar scale absorption for the
localized inverse, with a fixed power of the logarithm. -/

public section

namespace SigmaModel.LiftInverseSource

open Filter

/-- Every fixed power of the strength is absorbed by the Gaussian window tail. -/
theorem window_tail_absorption (A : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      b ^ A * Real.exp (-((Real.log b ^ 55) ^ 2) / (4 * C)) ≤ b⁻¹ := by
  let T := max 2 (4 * C * (A + 1))
  refine ⟨Real.exp T, Real.exp_lt_exp.mpr (lt_of_lt_of_le (by norm_num)
    (le_max_left _ _)), ?_⟩
  intro b hb
  have hbpos : 0 < b := (Real.exp_pos T).trans_le hb
  let s := Real.log b
  have hs : T ≤ s := (Real.le_log_iff_exp_le hbpos).mpr hb
  have hs₁ : 1 ≤ s := by dsimp [T] at hs; linarith [le_max_left 2 (4*C*(A+1))]
  have hs₂ : 4 * C * (A + 1) ≤ s := (le_max_right _ _).trans hs
  have hpow : s ^ 2 ≤ (s ^ 55) ^ 2 := by
    gcongr
    exact le_trans (by simp) (pow_le_pow_right₀ hs₁ (by norm_num : 1 ≤ 55))
  have hineq : (A + 1 : ℝ) * s ≤ (s ^ 55) ^ 2 / (4 * C) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs₂ (zero_le_one.trans hs₁)]
  have hbexp : Real.exp s = b := Real.exp_log hbpos
  rw [← hbexp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp, neg_div]
  linarith

/-- A fixed number of angle windows fits between the two prescribed scales. -/
theorem window_room (J : ℕ) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      Real.log b ^ 55 + (J + 1 : ℝ) * (3 * Real.log b ^ 55) ≤ Real.log b ^ 58 := by
  let T : ℝ := 2 + 3 * (J + 1)
  refine ⟨Real.exp T, Real.exp_lt_exp.mpr (by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) J]), ?_⟩
  intro b hb
  have hbpos : 0 < b := (Real.exp_pos T).trans_le hb
  let s := Real.log b
  have hs : T ≤ s := (Real.le_log_iff_exp_le hbpos).mpr hb
  have hs₁ : 1 ≤ s := by dsimp [T] at hs; linarith
  have hpow : 1 + 3 * (J + 1 : ℝ) ≤ s ^ 3 := by
    calc
      _ ≤ s := by dsimp [T] at hs; linarith
      _ ≤ s ^ 3 := by simpa using (pow_le_pow_right₀ hs₁ (by norm_num : 1 ≤ 3))
  change s ^ 55 + (J + 1 : ℝ) * (3 * s ^ 55) ≤ s ^ 58
  rw [show (58 : ℕ) = 55 + 3 by decide, pow_add]
  nlinarith [mul_le_mul_of_nonneg_left hpow (pow_nonneg (zero_le_one.trans hs₁) 55)]

/-- The fixed logarithmic contraction factor eventually becomes at most one. -/
theorem contraction_threshold (A : ℝ) (q : ℕ) (hA : 0 < A) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      A * b⁻¹ * Real.log b ^ q ≤ 1 := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le (q : ℝ) (a := 1) (ε := A⁻¹)
      zero_lt_one (inv_pos.mpr hA))
  let b₀ := max t (Real.exp 2)
  refine ⟨b₀, (Real.exp_lt_exp.mpr (by norm_num)).trans_le (le_max_right _ _), ?_⟩
  intro b hb
  have hb' : 0 < b := (Real.exp_pos 2).trans_le ((le_max_right _ _).trans hb)
  have h := ht b ((le_max_left _ _).trans hb)
  rw [Real.rpow_natCast, Real.rpow_one] at h
  calc
    _ ≤ A * b⁻¹ * (A⁻¹ * b) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

end SigmaModel.LiftInverseSource
