module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Scale arithmetic in the final estimate of Lemma 13.4, paper line 4623. -/

namespace Phi44.Proofs.Source

/-- An integer lag for the last application of (e.pairing). The possible
rounding loss is at most one power of b^κ. -/
public theorem source_lag_bounds (i j : ℕ) (hij : i ≤ j) :
    let d := j - i
    let q := (5 * d + 3) / 4
    j ≤ i + q ∧ i + q ≤ (5 * j + 3) / 4 ∧
      5 * (d : ℝ) / 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 5 * (d : ℝ) / 4 + 1 := by
  intro d q
  have hd : i + d = j := Nat.add_sub_of_le hij
  have hq : 5 * d ≤ 4 * q ∧ 4 * q ≤ 5 * d + 3 := by dsimp [q]; omega
  have h₁ : (5 : ℝ) * d ≤ 4 * q := by exact_mod_cast hq.1
  have h₂ : (4 : ℝ) * q ≤ 5 * d + 3 := by exact_mod_cast hq.2
  exact ⟨by omega, by omega, by linarith only [h₁], by linarith only [h₂]⟩

/-- Each contribution to the squared norm has the required exponent.
The factor b^κ in the third bound accounts for rounding the lag up. -/
public theorem source_decay_exponents {b κ d q : ℝ} (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 16)
    (hd : 0 ≤ d) (hq₁ : 5 * d / 4 ≤ q) (hq₂ : q ≤ 5 * d / 4 + 1) :
    b ^ (-(2 + 3 * κ) * d) ≤ b ^ (-(2 + κ) * d) ∧
      b ^ (-(3 - κ) * d) ≤ b ^ (-(2 + κ) * d) ∧
      b ^ (κ * q - (5 / 2 - κ) * d) ≤ b ^ κ * b ^ (-(2 + κ) * d) ∧
      b ^ (-(1 - κ) * (d + q)) ≤ b ^ (-(2 + κ) * d) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  refine ⟨Real.rpow_le_rpow_of_exponent_le hb ?_, Real.rpow_le_rpow_of_exponent_le hb ?_, ?_,
    Real.rpow_le_rpow_of_exponent_le hb ?_⟩
  · nlinarith only [mul_nonneg hκ hd]
  · nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * κ by linarith only [hκ']) hd]
  · rw [← Real.rpow_add hb₀]
    apply Real.rpow_le_rpow_of_exponent_le hb
    nlinarith only [mul_le_mul_of_nonneg_left hq₂ hκ,
      mul_nonneg (show 0 ≤ 1 / 2 - 13 * κ / 4 by linarith only [hκ']) hd]
  · have hpos : 0 ≤ 1 - κ := by linarith only [hκ']
    nlinarith only [mul_le_mul_of_nonneg_left hq₁ hpos,
      mul_nonneg (show 0 ≤ 1 / 4 - 13 * κ / 4 by linarith only [hκ']) hd]

end Phi44.Proofs.Source
