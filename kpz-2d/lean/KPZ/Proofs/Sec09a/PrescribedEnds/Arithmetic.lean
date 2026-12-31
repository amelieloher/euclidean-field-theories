module

public import KPZ.Defs.Sec09a.Crossing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scalar estimates for prescribed ends

The logarithmic information bound in the proof of Lemma 9.6 bounds the
normalized second moment. Each translated endpoint has coordinates at
distance at most half the mesh size from the centre of its square.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.PrescribedEnds

public theorem le_of_le_add_log {u K : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K)
    (h : u ≤ K * (1 + Real.log (1 + 4 * u))) : u ≤ (1 + 8 * K) ^ 2 := by
  let w := Real.sqrt (1 + 4 * u)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = 1 + 4 * u := Real.sq_sqrt (by linarith)
  have hw1 : 1 ≤ w := by nlinarith
  have hlog : Real.log (1 + 4 * u) ≤ 2 * (w - 1) := by
    have hlogw := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
    have hlogeq : Real.log w = Real.log (1 + 4 * u) / 2 :=
      Real.log_sqrt (by linarith)
    linarith
  have hu' : u ≤ 2 * K * w := by
    have h' := mul_le_mul_of_nonneg_left hlog hK
    nlinarith only [h, h', hK]
  have hw' : w ≤ 1 + 8 * K := by
    by_contra! hlt
    have hprod := mul_lt_mul_of_pos_right hlt (show 0 < w by linarith)
    nlinarith only [hprod, hw1, hw2, hu']
  have hu'' : u ≤ w ^ 2 := by linarith
  exact hu''.trans (pow_le_pow_left₀ hw hw' _)

/-- The centre of the square with index `m`, using mesh `2^i`. -/
@[expose] public noncomputable def squareCentre (i : ℕ) (m : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun j => (2 : ℝ) ^ i * ((m j : ℝ) + 1 / 2)

private theorem squareCentre_dist_coord (i : ℕ) (x : Plane) (j : Fin 2) :
    |(x - squareCentre i (squareIndex i x)) j| ≤ (2 : ℝ) ^ i / 2 := by
  let w := (2 : ℝ) ^ i
  have hw : 0 < w := by positivity
  have hm : (squareIndex i x j : ℝ) ≤ w⁻¹ * x j := by
    unfold squareIndex
    rw [zpow_neg, zpow_natCast]
    exact Int.floor_le _
  have hx : w⁻¹ * x j < (squareIndex i x j : ℝ) + 1 := by
    unfold squareIndex
    rw [zpow_neg, zpow_natCast]
    exact Int.lt_floor_add_one _
  have he : w * (w⁻¹ * x j) = x j := by rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  have hlow := mul_le_mul_of_nonneg_left hm hw.le
  have hhigh := mul_le_mul_of_nonneg_left hx.le hw.le
  rw [he] at hlow hhigh
  change |x j - w * ((squareIndex i x j : ℝ) + 1 / 2)| ≤ w / 2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Each recentered endpoint incurs at most the squared half-diagonal of its mesh square. -/
public theorem squareCentre_dist_sq (i : ℕ) (x : Plane) :
    ‖x - squareCentre i (squareIndex i x)‖ ^ 2 ≤ (4 : ℝ) ^ i / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h (j : Fin 2) :
      ‖(x - squareCentre i (squareIndex i x)) j‖ ^ 2 ≤ ((2 : ℝ) ^ i / 2) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (squareCentre_dist_coord i x j) _
  have hp : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  nlinarith only [h 0, h 1, hp]

end KPZ.PrescribedEnds
