module

public import SigmaModel.Statements.Bg.Lattice.InverseSqrtPolynomial

/-! # MatrixPolynomialLocal
Range and restriction of powers in the local inverse, L3950.
-/

public section

namespace SigmaModel.Bg

open Matrix

private theorem power_range {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (R : ℝ) (hdiag : ∀ i, d i i = 0)
    (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (H : Matrix ι ι ℝ) (hH : ∀ i j, R < d i j → H i j = 0) :
    ∀ n : ℕ, ∀ i j, (n : ℝ) * R < d i j → (H ^ n) i j = 0 := by
  intro n
  induction n with
  | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply_ne]
      rintro rfl
      simp [hdiag] at hij
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      intro i j hij
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (n : ℝ) * R < d i k
      · rw [ih i k hk, zero_mul]
      · have hkj : R < d k j := by
          have h := htri i k j
          linarith only [h, hij, le_of_not_gt hk]
        rw [hH k j hkj, mul_zero]

private theorem power_submatrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hdiag : ∀ i, d i i = 0) (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (H : Matrix ι ι ℝ) (hH : ∀ i j, R < d i j → H i j = 0)
    (U : Finset ι) (i : U) :
    ∀ n : ℕ, (∀ k, d i k ≤ (n : ℝ) * R → k ∈ U) → ∀ j : U,
      (H ^ n) i j = (H.submatrix (Subtype.val : U → ι) Subtype.val ^ n) i j := by
  classical
  intro n
  induction n with
  | zero =>
      intro _ j
      simp only [pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst j
        simp
      · have hval : (i : ι) ≠ (j : ι) := fun h => hij (Subtype.ext h)
        simp only [ite_eq_right hij, ite_eq_right hval]
  | succ n ih =>
      intro hU j
      have hU' (k : ι) (hk : d i k ≤ (n : ℝ) * R) : k ∈ U := by
        apply hU k
        exact hk.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hR)
      simp only [pow_succ, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k => k ∈ U)]
      have hzero :
          ∑ k ∈ Finset.univ.filter (fun k => k ∉ U), (H ^ n) i k * H k j = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hn : (n : ℝ) * R < d i k :=
          lt_of_not_ge fun h => (Finset.mem_filter.mp hk).2 (hU' k h)
        rw [power_range d R hdiag htri H hH n i k hn, zero_mul]
      rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun k _ => by rw [ih hU' k]

theorem MatrixPolynomialLocal.proof : MatrixPolynomialLocal.Stmt := by
  intro ι _ _ d R hR hdiag htri H hH a N P
  constructor
  · intro i j hij
    change (∑ k ∈ Finset.range (N + 1), a k • H ^ k : Matrix ι ι ℝ) i j = 0
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : (k : ℝ) ≤ N := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [power_range d R hdiag htri H hH k i j
      ((mul_le_mul_of_nonneg_right hkn hR).trans_lt hij), smul_zero]
  · intro U i j hU
    dsimp only [P]
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : (k : ℝ) ≤ N := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [power_submatrix d R hR hdiag htri H hH U i k
      (fun l hl => hU l (hl.trans (mul_le_mul_of_nonneg_right hkn hR))) j]

end SigmaModel.Bg
