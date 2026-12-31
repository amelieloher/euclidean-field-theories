module

public import SigmaModel.Proofs.Lift.Range.Geometry
public import SigmaModel.Proofs.Lift.Chart.Scales

/-! Reserve the finite polynomial and inverse radii below the s^11 patch in L4016. -/

public section

namespace SigmaModel.LiftRange

variable {n L : ℕ} (D : LiftStepData n L)

local notation "s" => Real.log D.strength

/-- One covariance radius, with one extra score radius for the mean. -/
@[expose] noncomputable def inverseRadius : ℝ := (2 * (⌈s ^ 2⌉₊ : ℝ) + 1) * baseRadius D

/-- Maximum radius of the inverse after the final Gaussian operator. -/
@[expose] noncomputable def correctionRadius : ℝ :=
  2 * baseRadius D + (2 * (D.order : ℝ) + 1) * inverseRadius D

theorem inverseRadius_nonneg : 0 ≤ inverseRadius D := by
  unfold inverseRadius
  exact mul_nonneg (by positivity) AuxGeometry.radius_nonneg

theorem base_le_inverseRadius : baseRadius D ≤ inverseRadius D := by
  unfold inverseRadius
  have hs : (1 : ℝ) ≤ 2 * (⌈s ^ 2⌉₊ : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) ⌈s ^ 2⌉₊]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hs AuxGeometry.radius_nonneg

theorem source_le_correctionRadius : 2 * baseRadius D ≤ correctionRadius D := by
  unfold correctionRadius
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * (D.order : ℝ) + 1)
    (inverseRadius_nonneg D)]

private theorem base_bound (hs : 1 ≤ s) (hL : (D.grid.side : ℝ) ≤ s) :
    baseRadius D ≤ 300 * s ^ 6 := by
  have ht : (1 + s) ^ 6 ≤ (2 * s) ^ 6 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + s) ^ 6)).le
  have hp : 1 ≤ s ^ 6 := one_le_pow₀ hs
  have hs6 : s ≤ s ^ 6 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hs (by decide : 1 ≤ 6))
  unfold baseRadius
  rw [mul_pow] at ht
  norm_num at ht
  linarith

private theorem inverse_bound (hs : 1 ≤ s) (hL : (D.grid.side : ℝ) ≤ s) :
    inverseRadius D ≤ 1500 * s ^ 8 := by
  have hc : (⌈s ^ 2⌉₊ : ℝ) ≤ 2 * s ^ 2 :=
    (Nat.ceil_lt_add_one (sq_nonneg s)).le.trans (by linarith [one_le_pow₀ hs (n := 2)])
  have hn : 2 * (⌈s ^ 2⌉₊ : ℝ) + 1 ≤ 5 * s ^ 2 := by
    linarith [one_le_pow₀ hs (n := 2)]
  unfold inverseRadius
  calc
    _ ≤ (5 * s ^ 2) * (300 * s ^ 6) := mul_le_mul hn (base_bound D hs hL)
      AuxGeometry.radius_nonneg (by positivity)
    _ = _ := by ring

/-- The common patch includes the covariance and drift data used by the inverse and the
conversion from the parent radius to a fine-site distance. -/
theorem correction_fits (hL : (D.grid.side : ℝ) ≤ s)
    (hs : 4000 * ((D.order : ℝ) + 2) ≤ s) :
    correctionRadius D + inverseRadius D + D.grid.side ≤ s ^ 11 := by
  have hs1 : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) D.order]
  have hpow : s ^ 6 ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by decide)
  have hs8 : s ≤ s ^ 8 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hs1 (by decide : 1 ≤ 8))
  have hbase : baseRadius D ≤ 300 * s ^ 8 := (base_bound D hs1 hL).trans (by linarith)
  have hinv := inverse_bound D hs1 hL
  have hfactor : 0 ≤ 2 * (D.order : ℝ) + 2 := by positivity
  have hcoef : 601 + 1500 * (2 * (D.order : ℝ) + 2) ≤ s := by
    linarith [Nat.cast_nonneg (α := ℝ) D.order]
  calc
    _ = 2 * baseRadius D + (2 * (D.order : ℝ) + 2) * inverseRadius D +
        D.grid.side := by unfold correctionRadius; ring
    _ ≤ (601 + 1500 * (2 * (D.order : ℝ) + 2)) * s ^ 8 := by
      nlinarith [mul_le_mul_of_nonneg_left hinv hfactor, hL.trans hs8]
    _ ≤ s * s ^ 8 := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = s ^ 9 := by ring
    _ ≤ _ := pow_le_pow_right₀ hs1 (by decide)

end SigmaModel.LiftRange
