module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators

/-! Telescoping a translated average, used at P2:L6398–6402. -/

public section

namespace SigmaModel.BondAverage

variable {E : Type*} [NormedAddCommGroup E]

/-- A path whose successive increments have norm at most D stays within
jD of its initial value. -/
theorem path_norm_sub_le (u : ℕ → E) {D : ℝ}
    (h : ∀ j, ‖u (j + 1) - u j‖ ≤ D) (j : ℕ) :
    ‖u j - u 0‖ ≤ (j : ℝ) * D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show u (j + 1) - u 0 = (u (j + 1) - u j) + (u j - u 0) by abel]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith [h j]

variable [NormedSpace ℝ E]

/-- The initial value is bounded by the long average plus a translation
error controlled by the distance between successive values. -/
theorem initial_norm_le (u : ℕ → E) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j, ‖u (j + 1) - u j‖ ≤ D) (m : ℕ) (hm : 0 < m) :
    ‖u 0‖ ≤ ‖∑ j ∈ Finset.range m, u j‖ / m + m * D := by
  have hsum : m • u 0 =
      (∑ j ∈ Finset.range m, u j) + (∑ j ∈ Finset.range m, (u 0 - u j)) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hb : ‖∑ j ∈ Finset.range m, (u 0 - u j)‖ ≤ (m : ℝ) * (m * D) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range m, (m : ℝ) * D := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_sub_rev]
        exact (path_norm_sub_le u h j).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) hD)
      _ = _ := by simp
  have hnorm := (norm_add_le (∑ j ∈ Finset.range m, u j)
      (∑ j ∈ Finset.range m, (u 0 - u j))).trans (add_le_add_right hb _)
  rw [← hsum, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hnorm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (mul_le_mul_iff_of_pos_right hm').mp
  rw [add_mul, div_mul_cancel₀ _ hm'.ne']
  nlinarith

end SigmaModel.BondAverage
