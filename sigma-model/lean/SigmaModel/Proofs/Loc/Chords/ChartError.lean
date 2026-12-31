module

public import SigmaModel.Defs.Loc.Chords

/-! Uniform chart and exceptional-set costs in the chord recurrence (L3083, L3095–L3098). -/

public section

namespace SigmaModel.LocChordWindow

theorem chartDeficitBound {b K : ℝ} (hb : 0 < b) (hs : 0 ≤ Real.log b) :
    (K * Real.log b ^ 30) ^ 2 / Real.sqrt b ≤
      K ^ 2 * (2 : ℝ) ^ 60 * (Nat.factorial 60 : ℝ) := by
  have hf : 0 < (Nat.factorial 60 : ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (Real.log b / 2) (by positivity) 60)
  have h' : Real.log b ^ 60 ≤ ((Nat.factorial 60 : ℝ) * (2 : ℝ) ^ 60) *
      Real.exp (Real.log b / 2) := by
    rw [div_pow] at h
    have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 60)).mp h
    exact h'.trans_eq (by ring)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb, mul_pow, ← pow_mul]
  norm_num only [Nat.reduceMul]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hh := mul_le_mul_of_nonneg_left h' (sq_nonneg K)
  convert hh using 1
  ring

theorem chartTailAbsorb {s c K : ℝ} (hs : 1 ≤ s) (hc : 0 < c) (hK : 0 < K)
    (hlarge : 2 * Real.log K / c ≤ s) :
    K * Real.exp (-c * s ^ 12) ≤ Real.exp (-(c / 2) * s ^ 12) := by
  have he : Real.log K ≤ c / 2 * s ^ 12 := by
    have h := (div_le_iff₀ hc).mp hlarge
    have hs' : s ≤ s ^ 12 := by
      simpa only [pow_one] using pow_le_pow_right₀ hs (by omega : 1 ≤ 12)
    exact (show Real.log K ≤ c / 2 * s by linarith).trans
      (mul_le_mul_of_nonneg_left hs' (by positivity))
  nth_rw 1 [← Real.exp_log hK]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [he])

theorem chartErrorAbsorb {b c p : ℝ} (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hs : 1 ≤ Real.log b) (hlarge : 8 / c ≤ Real.log b)
    (hp' : p ≤ 2 * Real.log b ^ (3 / 2 : ℝ)) :
    (2 * Real.sqrt b) * Real.exp (-(c / 2 * Real.log b ^ 12) / (2 * p)) ≤
      2 * Real.exp (-(Real.log b ^ 8) / p) := by
  let s := Real.log b
  have hs' : 1 ≤ s := hs
  have h₁ : s ≤ s ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hs' (by omega : 1 ≤ 4)
  have h₂ : s ^ 3 ≤ s ^ 8 := pow_le_pow_right₀ hs' (by omega)
  have hp₂ : p ≤ 2 * s ^ 2 := hp'.trans (by
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))
  have h₃ : s * p ≤ 2 * s ^ 8 := (mul_le_mul_of_nonneg_left hp₂ (by linarith)).trans
    ((show s * (2 * s ^ 2) = 2 * s ^ 3 by ring).le.trans
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
  have h₄ : 8 ≤ c * s ^ 4 := by
    have h := (div_le_iff₀ hc).mp hlarge
    exact (by linarith only [h] : 8 ≤ c * s).trans (mul_le_mul_of_nonneg_left h₁ hc.le)
  have h₅ : 8 * s ^ 8 ≤ c * s ^ 12 := by
    simpa only [mul_assoc, ← pow_add, show 4 + 8 = 12 by decide] using
      mul_le_mul_of_nonneg_right h₄ (pow_nonneg (by linarith : 0 ≤ s) 8)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  change s * (1 / 2) + -(c / 2 * s ^ 12) / (2 * p) ≤ -(s ^ 8) / p
  apply (le_div_iff₀ hp).mpr
  rw [add_mul, show -(c / 2 * s ^ 12) / (2 * p) * p = -(c * s ^ 12) / 4 by
    field_simp
    norm_num]
  linarith only [h₃, h₅]

end SigmaModel.LocChordWindow
