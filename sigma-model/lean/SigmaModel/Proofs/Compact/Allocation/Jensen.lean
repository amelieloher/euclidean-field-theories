module

public import SigmaModel.Statements.Compact.Tests
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Weighted Jensen estimate for CompactAllocationCoefficients (P2:L1130–1138)
-/

public section

namespace SigmaModel.Compact.AllocationProof

open Finset

theorem weighted_rpow {ι : Type*} [Fintype ι] (w t : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, w i * t i) ^ (5 / 2 : ℝ) ≤
      (∑ i, w i) ^ (3 / 2 : ℝ) * ∑ i, w i * t i ^ (5 / 2 : ℝ) := by
  let W := ∑ i, w i
  have hW : 0 ≤ W := sum_nonneg fun i _ => hw i
  rcases hW.eq_or_lt with h | h
  · have hz : ∀ i, w i = 0 := fun i =>
      le_antisymm ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans_eq h.symm) (hw i)
    simp [hz]
  have hn : ∑ i, w i / W = 1 := by rw [← sum_div]; exact div_self h.ne'
  have hj := (convexOn_rpow (p := (5 / 2 : ℝ)) (by norm_num)).map_sum_le
    (t := (univ : Finset ι)) (w := fun i => w i / W) (p := t)
    (fun i _ => div_nonneg (hw i) h.le) hn (fun i _ => ht i)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hj
  rw [Real.div_rpow (sum_nonneg fun i _ => mul_nonneg (hw i) (ht i)) h.le] at hj
  have hp : 0 < W ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos h _
  apply (div_le_iff₀ hp).mp at hj
  calc
    _ ≤ (∑ i, w i * t i ^ (5 / 2 : ℝ)) / W * W ^ (5 / 2 : ℝ) := hj
    _ = _ := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add h, Real.rpow_one]
      field_simp
      ring

theorem add_rpow_bound (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (5 / 2 : ℝ) ≤ 2 ^ (5 / 2 : ℝ) * (u ^ (5 / 2 : ℝ) + v ^ (5 / 2 : ℝ)) := by
  have hmax : 0 ≤ max u v := hu.trans (le_max_left _ _)
  calc
    _ ≤ (2 * max u v) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [le_max_left u v, le_max_right u v])
        (by norm_num)
    _ = 2 ^ (5 / 2 : ℝ) * (max u v) ^ (5 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hmax
    _ ≤ _ := by
      gcongr
      rcases le_total u v with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)

end SigmaModel.Compact.AllocationProof
