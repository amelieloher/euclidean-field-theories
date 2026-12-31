module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The increasing logarithmic correction

The deterministic inequalities in Step 5 of the proof of Lemma 9.10.
They retain the linear covariance term and optimize the resulting quadratic bound.
-/

namespace KPZ.LocalTest

/-- The increasing function used in the conditional association inequality. -/
@[expose] public noncomputable def logCorrection (Q a b : ℝ) : ℝ :=
  Real.log (a + b) - a / Q + (a + b) * a / Q ^ 2

/-- The logarithmic correction increases when either mass increases. -/
public theorem logCorrection_le {Q a b a' b' : ℝ} (hQ : 0 < Q) (ha : 0 ≤ a)
    (hs : 0 < a + b) (haa : a ≤ a') (hbb : b ≤ b') :
    logCorrection Q a b ≤ logCorrection Q a' b' := by
  let s := a + b
  let t := a' + b'
  have hst : s ≤ t := add_le_add haa hbb
  have ht : 0 < t := hs.trans_le hst
  have hlog : (t - s) / t ≤ Real.log t - Real.log s := by
    have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
    rw [Real.log_div hs.ne' ht.ne'] at h
    rw [sub_div, div_self ht.ne']
    linarith
  have hlog' : (a' - a) / t ≤ Real.log t - Real.log s :=
    (div_le_div_of_nonneg_right (by dsimp [s, t]; linarith) ht.le).trans hlog
  have hprod : t * (a' - a) ≤ t * a' - s * a := by
    linarith [mul_le_mul_of_nonneg_right hst ha]
  have hcoef : 0 ≤ 1 / t - 1 / Q + t / Q ^ 2 := by
    have hiden : 1 / t - 1 / Q + t / Q ^ 2 = (Q ^ 2 - t * Q + t ^ 2) / (t * Q ^ 2) := by
      field_simp
    rw [hiden]
    exact div_nonneg (by nlinarith [sq_nonneg (t - Q), sq_nonneg t, sq_nonneg Q]) (by positivity)
  have he : 0 ≤ (a' - a) / t - (a' - a) / Q + t * (a' - a) / Q ^ 2 := by
    convert mul_nonneg (sub_nonneg.mpr haa) hcoef using 1
    ring
  have hprod' := div_le_div_of_nonneg_right hprod (sq_nonneg Q)
  change Real.log s - a / Q + s * a / Q ^ 2 ≤ Real.log t - a' / Q + t * a' / Q ^ 2
  rw [sub_div, sub_div] at he
  rw [sub_div] at hlog' hprod'
  linarith

/-- The bound (A p²/Q-B/Q²), available for all positive (Q), implies the quartic bound.
The proof also covers zero matching probability. -/
public theorem quartic_bound {A B p h : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ Q : ℝ, 0 < Q → A * p ^ 2 / Q - B / Q ^ 2 ≤ h) :
    A ^ 2 / (4 * B) * p ^ 4 ≤ h := by
  by_cases hp : p = 0
  · rw [hp]
    simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero]
    by_contra! hh
    let Q := 1 + Real.sqrt (B / (-h))
    have hQ : 0 < Q := by dsimp [Q]; positivity
    have hbound' := hbound Q hQ
    simp only [hp, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, zero_sub] at hbound'
    have hsq := Real.sq_sqrt (div_nonneg hB.le (neg_pos.mpr hh).le)
    have hlt : B / (-h) < Q ^ 2 := by
      dsimp [Q]
      nlinarith [Real.sqrt_nonneg (B / (-h))]
    have hmul := (div_lt_iff₀ (neg_pos.mpr hh)).1 hlt
    have hle := (le_div_iff₀ (show 0 < Q ^ 2 by positivity)).1 (by simpa only [neg_neg] using neg_le_neg hbound')
    linarith
  · let Q := (2 * B) / (A * p ^ 2)
    have hQ : 0 < Q := by
      dsimp [Q]
      exact div_pos (by positivity) (mul_pos hA (sq_pos_of_ne_zero hp))
    have hEq : A * p ^ 2 / Q - B / Q ^ 2 = A ^ 2 / (4 * B) * p ^ 4 := by
      dsimp [Q]
      field_simp [hA.ne', hB.ne', hp]
      ring
    exact hEq ▸ hbound Q hQ

end KPZ.LocalTest
