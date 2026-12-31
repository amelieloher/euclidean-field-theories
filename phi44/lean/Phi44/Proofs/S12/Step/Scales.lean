module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Phi44.Proofs.S1314.TwoGrad.LagRatios

/-! Scale ratios and decay exponents in Steps 2–4 (lines 4379–4406). -/

public section

namespace Phi44.Proofs.S12Step

theorem response_ratios {b R : ℝ} (hb : 1 ≤ b) {m k : ℕ} (hm : 2 * k ≤ m)
    (hR : R ∈ Set.Icc (b ^ m) (b ^ (m + 1))) :
    0 < R ∧
    b ^ (m - 2 * k) / R ≤ (b ^ (2 * k))⁻¹ ∧
    b ^ (m - k) / R ≤ (b ^ k)⁻¹ ∧
    (b ^ (k + 1))⁻¹ ≤ b ^ (m - k) / R ∧
    Real.sqrt ((b ^ (m - k)) ^ 2 / R ^ 2) = b ^ (m - k) / R := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hR₀ : 0 < R := (pow_pos hb₀ _).trans_le hR.1
  have hupper (i : ℕ) (hi : i ≤ m) : b ^ (m - i) / R ≤ (b ^ i)⁻¹ := by
    refine (div_le_div_of_nonneg_left (pow_nonneg hb₀.le _) (pow_pos hb₀ _) hR.1).trans_eq ?_
    simpa only [Real.rpow_neg hb₀.le, Real.rpow_natCast] using
      TwoGrad.length_ratio hb₀ (Nat.sub_add_cancel hi)
  have hlower : (b ^ (k + 1))⁻¹ ≤ b ^ (m - k) / R := by
    have hh := TwoGrad.length_ratio hb₀ (show m - k + (k + 1) = m + 1 by omega)
    rw [Real.rpow_neg hb₀.le, Real.rpow_natCast] at hh
    rw [← hh]
    exact div_le_div_of_nonneg_left (pow_nonneg hb₀.le _) hR₀ hR.2
  refine ⟨hR₀, hupper _ hm, hupper _ (by omega), hlower, ?_⟩
  rw [← div_pow, Real.sqrt_sq (div_nonneg (pow_nonneg hb₀.le _) hR₀.le)]

theorem decay_beats_growth {b κ : ℝ} (hb : 1 ≤ b) (hκ' : κ ≤ 1 / 8)
    (k : ℕ) :
    (b ^ (2 * κ * k)) * b ^ (-(k : ℝ) / 2) ≤ b ^ (-(2 * κ * k)) ∧
    (b ^ (2 * κ * k)) * b ^ (-(4 * κ * k)) = b ^ (-(2 * κ * k)) ∧
    b ^ (-(k : ℝ)) ≤ b ^ (-(k : ℝ) / 2) ∧
    b ^ (-(2 * (k : ℝ))) ≤ b ^ (-(k : ℝ) / 2) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hx := mul_le_mul_of_nonneg_right hκ' hk
  refine ⟨?_, ?_, Real.rpow_le_rpow_of_exponent_le hb (by linarith),
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)⟩
  · rw [← Real.rpow_add hb₀]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith only [hx])
  · rw [← Real.rpow_add hb₀]
    congr 1
    ring

end Phi44.Proofs.S12Step
