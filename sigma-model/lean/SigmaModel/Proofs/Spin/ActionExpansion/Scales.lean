module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size estimates for SpinActionExpansion

L3291–L3295, L3326, and L3472–L3477 use a torus of polylogarithmic size.
Its chart scale times the noise is small, and the kinetic cutoff tail
is smaller than the required power of the strength.
-/

public section

namespace SigmaModel.SpinActionExpansion

open Filter

theorem noise_sq {b : ℝ} (hb : 0 < b) : spinNoise b ^ 2 = b⁻¹ := by
  rw [spinNoise, inv_pow, Real.sq_sqrt hb.le]

theorem noise_mul_pow_eventually (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ σ : ℝ, 0 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      spinNoise b * σ ^ m ≤ ε := by
  let C : ℝ := 4 ^ m
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).bound
    (div_pos hε hC)
  filter_upwards [hlog, h, eventually_ge_atTop (1 : ℝ)] with b hb hh hb₁ σ hσ hσ'
  have hroot : 0 < Real.sqrt b := Real.sqrt_pos.2 (zero_lt_one.trans_le hb₁)
  have hpow : Real.log b ^ m ≤ ε / C * Real.sqrt b := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hb) m),
      Real.norm_of_nonneg hroot.le] using hh
  have hσb : σ ≤ 4 * Real.log b := by linarith
  rw [spinNoise, ← div_eq_inv_mul, div_le_iff₀ hroot]
  calc
    σ ^ m ≤ (4 * Real.log b) ^ m := pow_le_pow_left₀ hσ hσb _
    _ = C * Real.log b ^ m := mul_pow _ _ _
    _ ≤ C * (ε / C * Real.sqrt b) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = ε * Real.sqrt b := by field_simp

theorem exp_kinetic_tail_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ b : ℝ in atTop, ∀ σ : ℝ, 1 + Real.log b / 2 ≤ σ →
      Real.exp (-a * σ ^ 5) ≤ spinNoise b ^ 4 := by
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (8 / a)
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with b hl hb σ hσ
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hσ₁ : 1 ≤ σ := by linarith [Real.log_nonneg hb]
  have haσ : 4 ≤ a * σ := by
    have h := mul_le_mul_of_nonneg_left hl ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h
    nlinarith
  have hσpow : σ ≤ σ ^ 4 := le_self_pow₀ hσ₁ (by norm_num)
  have hlarge : 4 ≤ a * σ ^ 4 := haσ.trans (mul_le_mul_of_nonneg_left hσpow ha.le)
  have hle : -a * σ ^ 5 ≤ -(2 * Real.log b) := by
    have hm := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans hσ₁)
    nlinarith
  calc
    _ ≤ Real.exp (-(2 * Real.log b)) := Real.exp_le_exp.mpr hle
    _ = spinNoise b ^ 4 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hbpos,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, noise_sq hbpos, inv_pow, pow_two]

end SigmaModel.SpinActionExpansion
