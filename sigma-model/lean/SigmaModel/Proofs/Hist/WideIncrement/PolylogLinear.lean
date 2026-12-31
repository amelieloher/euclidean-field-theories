module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A shifted polylogarithm is eventually below any linear function

Used for `HistoryWideIncrement` (P2:L2182–2187): a logarithmic margin is small compared with
the strength.
-/

public section

namespace SigmaModel.HistoryWideIncrement

/-- A power of `1 + log b`, with any coefficient and shift, is eventually below `δ * b`. -/
theorem eventually_add_mul_one_add_log_pow_le (a K : ℝ) (Q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b₀ : ℝ, ∀ b, b₀ ≤ b → a + K * (1 + Real.log b) ^ Q ≤ δ * b := by
  have hM : 0 < |K| * 2 ^ Q + 1 := by positivity
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := Q)).def
    (show 0 < δ / 2 / (|K| * 2 ^ Q + 1) by positivity)
  have hall : ∀ᶠ b : ℝ in Filter.atTop, a + K * (1 + Real.log b) ^ Q ≤ δ * b := by
    filter_upwards [hlog, Filter.eventually_ge_atTop (Real.exp 1),
      Filter.eventually_ge_atTop (2 * a / δ)] with b h hbe hba
    have hb0 : 0 < b := (Real.exp_pos 1).trans_le hbe
    have h1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr hbe
    have hpow0 : 0 ≤ Real.log b ^ Q := pow_nonneg (zero_le_one.trans h1) _
    rw [Real.norm_of_nonneg hpow0, id, Real.norm_of_nonneg hb0.le] at h
    have h2 : (1 + Real.log b) ^ Q ≤ 2 ^ Q * Real.log b ^ Q := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) Q
    have h3 : K * (1 + Real.log b) ^ Q ≤ (|K| * 2 ^ Q + 1) * Real.log b ^ Q := by
      have h4 := mul_le_mul (le_abs_self K) h2 (pow_nonneg (by linarith) Q) (abs_nonneg K)
      nlinarith
    have h5 : (|K| * 2 ^ Q + 1) * Real.log b ^ Q ≤ δ / 2 * b := by
      refine (mul_le_mul_of_nonneg_left h hM.le).trans_eq ?_
      field_simp
    have h6 : 2 * a ≤ b * δ := (div_le_iff₀ hδ).mp hba
    linarith
  exact Filter.eventually_atTop.mp hall

end SigmaModel.HistoryWideIncrement

end
