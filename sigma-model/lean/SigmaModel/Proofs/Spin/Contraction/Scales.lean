module

public import SigmaModel.Defs.Spin.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choosing the strength threshold in SpinCentredContraction

Fixed powers of the chart scale are absorbed by the noise at L3470.
-/

public section

namespace SigmaModel.SpinContraction

open Filter

/-- A fixed power of the allowed chart scale times the noise tends uniformly to zero. -/
theorem noise_mul_log_pow_small (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 0 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      spinNoise b * σ ^ m ≤ ε := by
  let η := ε / 4 ^ m
  have hη : 0 < η := by dsimp only [η]; positivity
  have H := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).bound hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (H.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  let b₀ := max 2 M
  have hb₀ : 1 < b₀ := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨b₀, hb₀, fun b σ hb hσ hσ' => ?_⟩
  obtain ⟨h, hlog⟩ := hM b ((le_max_right _ _).trans hb)
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  have hlog₀ : 0 ≤ Real.log b := zero_le_one.trans hlog
  have hpow : Real.log b ^ m ≤ η * Real.sqrt b := by
    simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg hlog₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hbpos.le _)] using h
  have hσ₄ : σ ≤ 4 * Real.log b := by linarith
  have hpow' : σ ^ m ≤ 4 ^ m * (η * Real.sqrt b) := by
    calc
      _ ≤ (4 * Real.log b) ^ m := pow_le_pow_left₀ hσ hσ₄ _
      _ = 4 ^ m * Real.log b ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsqrt := Real.sqrt_pos_of_pos hbpos
  rw [spinNoise, ← div_eq_inv_mul]
  refine (div_le_iff₀ hsqrt).2 (hpow'.trans_eq ?_)
  dsimp only [η]
  field_simp

end SigmaModel.SpinContraction
