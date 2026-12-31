module

public import YMFlow.M1.Proofs.Symbols.GreenShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.Misc.Misc11

/-!
# `Green`: elementary bounds for `|h(k)|²`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

theorem two_sub_ge {u : ℝ} (hu : |u| ≤ Real.pi) : 4 / Real.pi ^ 2 * u ^ 2 ≤ 2 - 2 * Real.cos u := by
  have := Real.cos_le_one_sub_mul_cos_sq hu
  have e : 4 / Real.pi ^ 2 * u ^ 2 = 2 * (2 / Real.pi ^ 2 * u ^ 2) := by ring
  linarith

theorem two_sub_ge_fourth (u : ℝ) : u ^ 2 - u ^ 4 / 12 ≤ 2 - 2 * Real.cos u := by
  have hs : 2 - 2 * Real.cos u = 4 * Real.sin (|u| / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (|u| / 2)
    have e : 2 * (|u| / 2) = |u| := by ring
    rw [e] at h
    have : Real.cos |u| = Real.cos u := by
      rcases abs_cases u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; simp
    rw [this] at h
    linarith
  rw [hs]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have ht : 0 < |u| / 2 := by positivity
  have h1 := Real.sin_gt_sub_cube ht
  set t := |u| / 2 with htdef
  have hu2 : u ^ 2 = 4 * t ^ 2 := by rw [htdef, div_pow, sq_abs]; ring
  have hu4 : u ^ 4 = 16 * t ^ 4 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, hu2]; ring
  rw [hu2, hu4]
  by_cases h : 0 ≤ t - t ^ 3 / 6
  · have := pow_le_pow_left₀ h h1.le 2
    nlinarith [pow_nonneg ht.le 6]
  · rw [not_le] at h
    nlinarith [sq_nonneg (Real.sin t), pow_pos ht 3, pow_pos ht 2]

theorem hsq_le (κ : Dir → ℝ) : hsq κ ≤ Lib.Misc.sqn κ := by
  rw [Lib.Misc.hsq_eq_Symbols]
  exact Finset.sum_le_sum fun i _ => Lib.Misc.two_sub_le _

theorem hsq_ge {κ : Dir → ℝ} (hκ : κ ∈ kbox) : 4 / Real.pi ^ 2 * Lib.Misc.sqn κ ≤ hsq κ := by
  rw [Lib.Misc.hsq_eq_Symbols, Lib.Misc.sqn, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => two_sub_ge (abs_le.2 ⟨hκ.1 i, hκ.2 i⟩)

theorem hsq_ge_fourth (κ : Dir → ℝ) : Lib.Misc.sqn κ - Lib.Misc.sqn κ ^ 2 / 12 ≤ hsq κ := by
  rw [Lib.Misc.hsq_eq_Symbols]
  have h : ∑ i, (κ i ^ 2 - κ i ^ 4 / 12) ≤ ∑ i, (2 - 2 * Real.cos (κ i)) :=
    Finset.sum_le_sum fun i _ => two_sub_ge_fourth _
  refine le_trans ?_ h
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Lib.Misc.sqn]
  have : ∑ i, κ i ^ 4 ≤ (∑ i, κ i ^ 2) ^ 2 := by
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1), sq_nonneg (κ 2), sq_nonneg (κ 3),
      mul_nonneg (sq_nonneg (κ 0)) (sq_nonneg (κ 1)), mul_nonneg (sq_nonneg (κ 0)) (sq_nonneg (κ 2)),
      mul_nonneg (sq_nonneg (κ 0)) (sq_nonneg (κ 3)), mul_nonneg (sq_nonneg (κ 1)) (sq_nonneg (κ 2)),
      mul_nonneg (sq_nonneg (κ 1)) (sq_nonneg (κ 3)), mul_nonneg (sq_nonneg (κ 2)) (sq_nonneg (κ 3))]
  linarith

theorem sqn_le_of_mem {κ : Dir → ℝ} (hκ : κ ∈ kbox) : Lib.Misc.sqn κ ≤ 4 * Real.pi ^ 2 := by
  have : ∀ i, κ i ^ 2 ≤ Real.pi ^ 2 := fun i => sq_le_sq' (by linarith [hκ.1 i]) (hκ.2 i)
  calc Lib.Misc.sqn κ ≤ ∑ _i : Dir, Real.pi ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = 4 * Real.pi ^ 2 := by simp

end YMFlow.M1.Symbols
