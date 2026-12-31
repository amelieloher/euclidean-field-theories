module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ratios among the three corrector lengths

Moving from the middle length to the next length changes
the ratio by a factor of (b). The deterministic lag
overcomes that factor as well as the taper losses.
-/

namespace Phi44.Proofs.TwoGrad

/-- Convert the power of a scale difference to the
quotient of the lengths. -/
public theorem length_ratio {b : ℝ} (hb : 0 < b) {i j q : ℕ} (h : i+q = j) :
    b ^ i / b ^ j = b ^ (-(q : ℝ)) := by
  rw [← h, pow_add, Real.rpow_neg hb.le, Real.rpow_natCast]
  field_simp [pow_ne_zero (n := i) hb.ne', pow_ne_zero (n := q) hb.ne']

/-- The extra factor from (i+1) can be absorbed in one
power of the small coupling. -/
public theorem later_profile_scales {b κ u : ℝ} (hb : 1 < b) (hκ : 0 < κ)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hub : u ≤ b⁻¹) (huκ : u ≤ (b ^ (2*κ))⁻¹)
    {i j q : ℕ} (_hq : 1 ≤ q) (hij : i+q = j)
    (hLag : b ^ (-(q : ℝ)) ≤ u ^ 32) (hKap : b ^ (-(κ * (q : ℝ))) ≤ u ^ 16) :
    ∀ n ≤ i+1, b ^ n / b ^ j ≤ u ^ 15 ∧ b ^ (-(2 * κ * ((j : ℝ) - n))) ≤ u ^ 14 := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hbb : b ≤ u⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hu hub
  have hbκ : b ^ (2*κ) ≤ u⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hu huκ
  have hSmall : u⁻¹ * u ^ 32 ≤ u ^ 15 := by
    calc
      _ = u ^ 31 := by field_simp
      _ = u ^ 15 * u ^ 16 := by ring
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hu.le _) (pow_le_one₀ hu.le hu₁)
  have hSmall' : u⁻¹ * u ^ 32 ≤ u ^ 14 := by
    calc
      _ ≤ u ^ 15 := hSmall
      _ = u ^ 14 * u := by ring
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hu.le _) hu₁
  intro n hn
  constructor
  · calc
      _ ≤ b ^ (i+1) / b ^ j := div_le_div_of_nonneg_right ((pow_right_mono₀ hb.le) hn) (pow_nonneg hb₀.le _)
      _ = b * b ^ (-(q : ℝ)) := by rw [pow_succ, mul_comm, mul_div_assoc, length_ratio hb₀ hij]
      _ ≤ u⁻¹ * u ^ 32 := mul_le_mul hbb hLag (Real.rpow_nonneg hb₀.le _) (inv_nonneg.mpr hu.le)
      _ ≤ _ := hSmall
  have hnj : ((n : ℝ) + (q : ℝ)) ≤ (j : ℝ) + 1 := by exact_mod_cast (show n+q ≤ j+1 by omega)
  have hx : -(2 * κ * ((j : ℝ) - n)) ≤ 2*κ + 2 * (-(κ * (q : ℝ))) := by
    nlinarith only [mul_le_mul_of_nonneg_left hnj hκ.le]
  have hLag' := pow_le_pow_left₀ (Real.rpow_nonneg hb₀.le _) hKap 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb₀.le] at hLag'
  norm_num only [Nat.cast_ofNat] at hLag'
  calc
    _ ≤ b ^ (2*κ + 2 * (-(κ * (q : ℝ)))) := Real.rpow_le_rpow_of_exponent_le hb.le hx
    _ = b ^ (2*κ) * b ^ (-(κ * (q : ℝ)) * 2) := by rw [Real.rpow_add hb₀, mul_comm (2 : ℝ) (-(κ * (q : ℝ)))]
    _ ≤ u⁻¹ * (u ^ 16)^2 := mul_le_mul hbκ hLag' (Real.rpow_nonneg hb₀.le _) (inv_nonneg.mpr hu.le)
    _ = u⁻¹ * u ^ 32 := by rw [← pow_mul]
    _ ≤ _ := hSmall'

/-- The test band has a fixed positive lower spectral parameter
and determines the factor from Step 1. -/
public theorem tested_transfer_factor {b σ u : ℝ} (hb : 0 < b) {k : ℕ}
    (hu : u ≤ σ) (hU : 0 ≤ u) (hσ : σ ≤ (b ^ k)⁻¹ ^ 2) :
    (u + σ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * b ^ (-(k : ℝ) / 2) := by
  have hσ₀ := hU.trans hu
  have h := Real.rpow_le_rpow (add_nonneg hU hσ₀) (show u + σ ≤ 2 * (b ^ k)⁻¹ ^ 2 by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _)] at h
  refine h.trans_eq ?_
  congr 1
  have he : b ^ (-(k : ℝ)) = (b ^ k)⁻¹ := by rw [Real.rpow_neg hb.le, Real.rpow_natCast]
  rw [← he, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le]
  congr 1
  ring

end Phi44.Proofs.TwoGrad
