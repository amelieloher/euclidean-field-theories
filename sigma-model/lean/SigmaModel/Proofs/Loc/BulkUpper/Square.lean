module

public import SigmaModel.Proofs.Loc.Score.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Choosing the square of L3185 for `LocBulkUpper`. -/

public section

namespace SigmaModel.LocBulkUpper

open Filter

/-- Round down to a multiple of four while losing at most half the side. -/
theorem exists_four_dvd_side {x : ℝ} (hx : 8 ≤ x) :
    ∃ v : ℕ, 4 ∣ v ∧ 3 ≤ v ∧ x / 2 ≤ (v : ℝ) ∧ (v : ℝ) ≤ x := by
  let v := 4 * ⌊x / 4⌋₊
  have hfloor := Nat.floor_le (show 0 ≤ x / 4 by linarith)
  have hfloor' := Nat.lt_floor_add_one (x / 4)
  have hcast : (v : ℝ) = 4 * (⌊x / 4⌋₊ : ℝ) := by
    simp [v]
  have hlo : x / 2 ≤ (v : ℝ) := by linarith
  have hv : 3 ≤ v := by
    exact_mod_cast (show (3 : ℝ) ≤ v by linarith)
  exact ⟨v, dvd_mul_right _ _, hv, hlo, by linarith⟩

/-- The mesoscopic side both fits the pin range and dominates the admission width. -/
theorem eventually_square {C : ℝ} (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, 2 ≤ b ∧ 1 ≤ Real.log b ∧
      ∃ v : ℕ, 4 ∣ v ∧ 3 ≤ v ∧
        (v : ℝ) ≤ Real.sqrt b * Real.log b ^ (-12 : ℤ) ∧
        17 * C * Real.log b ^ 2 ≤ (v : ℝ) ∧
        b ≤ 4 * (v : ℝ) ^ 2 * Real.log b ^ 24 := by
  let J : ℝ := 8 + 34 * C
  have hJ : 0 < J := by dsimp [J]; positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    LocScore.logPower_eventually_le 14 (a := 1 / 2) (ε := J⁻¹)
      (by norm_num) (inv_pos.mpr hJ)] with b hb hl hgrowth
  have hlpos : 0 < Real.log b := by linarith
  rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, ← div_eq_inv_mul, le_div_iff₀ hJ] at hgrowth
  let x := Real.sqrt b / Real.log b ^ 12
  have hx : J * Real.log b ^ 2 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ (by positivity)]
    convert hgrowth using 1; ring
  have hl2 : 1 ≤ Real.log b ^ 2 := one_le_pow₀ hl
  have hx8 : 8 ≤ x := by
    have hJ8 : 8 ≤ J := by dsimp [J]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hl2 hJ.le]
  obtain ⟨v, hv4, hv3, hvlo, hvhi⟩ := exists_four_dvd_side hx8
  have hpin : (v : ℝ) ≤ Real.sqrt b * Real.log b ^ (-12 : ℤ) := by
    convert hvhi using 1
    simp [x, div_eq_mul_inv, zpow_neg]
  have hadm : 17 * C * Real.log b ^ 2 ≤ (v : ℝ) := by
    dsimp [J] at hx
    nlinarith [mul_nonneg (show 0 ≤ C by positivity) (sq_nonneg (Real.log b))]
  have hs : Real.sqrt b ≤ 2 * (v : ℝ) * Real.log b ^ 12 := by
    change Real.sqrt b / Real.log b ^ 12 / 2 ≤ (v : ℝ) at hvlo
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)] at hvlo
    convert hvlo using 1; ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg b) hs 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  refine ⟨hb, hl, v, hv4, hv3, hpin, hadm, ?_⟩
  convert hsq using 1; ring

end SigmaModel.LocBulkUpper
