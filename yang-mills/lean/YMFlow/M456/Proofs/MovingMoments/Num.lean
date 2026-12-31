module

public import YMFlow.Paper.Defs.S13
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential

/-!
# l.movingmoments: the numbers (13:262, 13:285)

`s = ⌊α^{θ₀}⌋`, `r = 4s` (the paper's `r = 4⌊α^{θ₀}⌋`): for `α ≥ max(1, j₀³⁶)`, `1 ≤ s`, `j₀ ≤ s`, `s³⁶ ≤ α`
(so `s¹⁸α^{-1/2} ≤ 1`), `1/s ≤ 2α^{-θ₀}`; and `L/ℓ_m > 80α ≥ 80s` from (e.side) when `α` is large.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow

theorem theta0_pos : 0 < theta0 := by unfold theta0; norm_num

theorem one_le_rpow_theta0 {α : ℝ} (hα : 1 ≤ α) : 1 ≤ α ^ theta0 :=
  Real.one_le_rpow hα theta0_pos.le

theorem rpow_theta0_pow {α : ℝ} (hα : 0 ≤ α) : (α ^ theta0) ^ (36 : ℕ) = α := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα]
  unfold theta0
  norm_num

/-- `s = ⌊α^{θ₀}⌋` is at least `1`. -/
theorem one_le_floor {α : ℝ} (hα : 1 ≤ α) : 1 ≤ ⌊α ^ theta0⌋₊ :=
  Nat.le_floor (by exact_mod_cast one_le_rpow_theta0 hα)

/-- `j₀ ≤ s` if `j₀³⁶ ≤ α`. -/
theorem le_floor_of_pow {α : ℝ} {j : ℕ} (hα : 1 ≤ α) (hj : (j : ℝ) ^ 36 ≤ α) : j ≤ ⌊α ^ theta0⌋₊ := by
  refine Nat.le_floor ?_
  have h0 : (0 : ℝ) ≤ α ^ theta0 := (zero_le_one.trans (one_le_rpow_theta0 hα))
  by_contra hlt
  rw [not_le] at hlt
  have : (α ^ theta0) ^ (36 : ℕ) < (j : ℝ) ^ 36 := pow_lt_pow_left₀ hlt h0 (by norm_num)
  rw [rpow_theta0_pow (by linarith)] at this
  linarith

/-- `s³⁶ ≤ α`. -/
theorem floor_pow_le {α : ℝ} (hα : 1 ≤ α) : ((⌊α ^ theta0⌋₊ : ℕ) : ℝ) ^ 36 ≤ α := by
  have h1 : ((⌊α ^ theta0⌋₊ : ℕ) : ℝ) ≤ α ^ theta0 :=
    Nat.floor_le (zero_le_one.trans (one_le_rpow_theta0 hα))
  calc ((⌊α ^ theta0⌋₊ : ℕ) : ℝ) ^ 36 ≤ (α ^ theta0) ^ (36 : ℕ) := pow_le_pow_left₀ (by positivity) h1 _
    _ = α := rpow_theta0_pow (by linarith)

/-- `s ≤ α^{θ₀}`. -/
theorem floor_le_rpow {α : ℝ} (hα : 1 ≤ α) : ((⌊α ^ theta0⌋₊ : ℕ) : ℝ) ≤ α ^ theta0 :=
  Nat.floor_le (zero_le_one.trans (one_le_rpow_theta0 hα))

/-- `α^{θ₀} ≤ α`. -/
theorem rpow_theta0_le {α : ℝ} (hα : 1 ≤ α) : α ^ theta0 ≤ α := by
  calc α ^ theta0 ≤ α ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hα (by unfold theta0; norm_num)
    _ = α := Real.rpow_one α

/-- `1/s ≤ 2α^{-θ₀}`. -/
theorem inv_floor_le {α : ℝ} (hα : 1 ≤ α) : ((⌊α ^ theta0⌋₊ : ℕ) : ℝ)⁻¹ ≤ 2 * α ^ (-theta0) := by
  set s := ⌊α ^ theta0⌋₊
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast one_le_floor hα
  have hlt : α ^ theta0 < s + 1 := Nat.lt_floor_add_one _
  have hpos : 0 < α ^ theta0 := zero_lt_one.trans_le (one_le_rpow_theta0 hα)
  rw [Real.rpow_neg (by linarith)]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have : α ^ theta0 ≤ 2 * s := by linarith
  calc (1 : ℝ) = α ^ theta0 * (α ^ theta0)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ (2 * s) * (α ^ theta0)⁻¹ := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hpos.le)
    _ = 2 * (α ^ theta0)⁻¹ * s := by ring

/-- `s¹⁸ α^{-1/2} ≤ 1`. -/
theorem floor_pow_mul_le {α : ℝ} (hα : 1 ≤ α) :
    ((⌊α ^ theta0⌋₊ : ℕ) : ℝ) ^ 18 * α ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  set t : ℝ := ((⌊α ^ theta0⌋₊ : ℕ) : ℝ)
  have h36 : t ^ 36 ≤ α := floor_pow_le hα
  have hα0 : 0 < α := by linarith
  have hs : t ^ 18 ≤ Real.sqrt α := by
    rw [Real.le_sqrt (by positivity) hα0.le]
    calc (t ^ 18) ^ 2 = t ^ 36 := by ring
      _ ≤ α := h36
  rw [Real.rpow_neg hα0.le, ← Real.sqrt_eq_rpow]
  rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hα0)]
  linarith

/-- `α^{-1/2} ≤ α^{-θ₀}`. -/
theorem rpow_half_le_theta0 {α : ℝ} (hα : 1 ≤ α) : α ^ (-(1 / 2 : ℝ)) ≤ α ^ (-theta0) :=
  Real.rpow_le_rpow_of_exponent_le hα (by unfold theta0; norm_num)

/-- `α^{-1/2} α^{-1/2} = α⁻¹`. -/
theorem rpow_half_mul {α : ℝ} (hα : 0 < α) : α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) = α⁻¹ := by
  rw [← Real.rpow_add hα]
  norm_num
  exact Real.rpow_neg_one α

/-- (e.side) gives a large torus (13:262): `L ≥ exp((α/2 - a)/κ)` and `α` large give `L > 80α`. -/
theorem side_large {κ a α L : ℝ} (hκ : 0 < κ) (hα1 : 1 ≤ α) (ha : 4 * |a| ≤ α) (hk : 2560 * κ ^ 2 < α)
    (hL : Real.exp ((α / 2 - a) / κ) ≤ L) : 80 * α < L := by
  have hy : α / (4 * κ) ≤ (α / 2 - a) / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    have : a ≤ |a| := le_abs_self a
    nlinarith
  have hy0 : 0 ≤ α / (4 * κ) := by positivity
  have he := Real.quadratic_le_exp_of_nonneg (hy0.trans hy)
  have hq : (α / (4 * κ)) ^ 2 ≤ ((α / 2 - a) / κ) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have hsq : (α / (4 * κ)) ^ 2 = α ^ 2 / (16 * κ ^ 2) := by
    field_simp
    ring
  have h80 : 80 * α < α ^ 2 / (32 * κ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 ≤ (α / 2 - a) / κ := hy0.trans hy
  have hq' : α ^ 2 / (16 * κ ^ 2) ≤ ((α / 2 - a) / κ) ^ 2 := hsq ▸ hq
  have h32 : α ^ 2 / (32 * κ ^ 2) = (α ^ 2 / (16 * κ ^ 2)) / 2 := by field_simp; ring
  have hpos2 : 0 ≤ (α / 2 - a) / κ := hpos
  linarith

end YMFlow.M456.Proofs.MovingMoments
