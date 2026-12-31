module

public import YMFlow.M1.Proofs.Symbols.GreenMain
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Taylor.Taylor36

/-!
# `Green`: the statement
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem diag_le_diag {x y : Dir → ℝ} (h : ∀ i, x i ≤ y i) :
    (diagonal fun i => (x i : ℂ)) ≤ (diagonal fun i => (y i : ℂ)) := by
  rw [Matrix.le_iff, Matrix.diagonal_sub]
  refine Matrix.PosSemidef.diagonal fun i => ?_
  simp only [Pi.zero_apply]
  rw [← Complex.ofReal_sub, Complex.zero_le_real]
  exact sub_nonneg.2 (h i)

theorem scalar_eq_diagonal (c : ℝ) :
    ((c : ℂ)) • (1 : Matrix Dir Dir ℂ) = diagonal fun _ => (c : ℂ) := by
  ext i i'
  by_cases h : i = i' <;> simp [h]

theorem green_all {b : ℕ} (hb : Odd b) (r : ℕ) (hr : 1 ≤ r) (j : ℕ) :
    YMFlow.Symbols.Green b r j (greenc r) (greenC r) := by
  intro k hk0
  obtain ⟨k', m, hk', rfl⟩ := exists_reduce k
  have hh : hsq (k' + fun α => 2 * Real.pi * (m α : ℝ)) = hsq k' := Lib.Taylor.hsq_add_int k' m
  rw [hh] at hk0 ⊢
  have hpos : 0 < hsq k' := lt_of_le_of_ne (Lib.Misc.hsq_nonneg k') (Ne.symm hk0)
  simp only
  rw [conjSymbol_green]
  have hg : ∀ i, gsum b r j i (k' + fun α => 2 * Real.pi * (m α : ℝ)) = gsum b r j i k' :=
    fun i => gsum_add_int hb r j i k' m
  simp_rw [hg]
  have hD : ((hsq k' : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ) = diagonal fun _ => ((1 / hsq k' : ℝ) : ℂ) := by
    rw [← scalar_eq_diagonal]
    push_cast
    simp
  have hc : ∀ x : ℝ, (x : ℂ) • ((hsq k' : ℂ)⁻¹ • (1 : Matrix Dir Dir ℂ)) =
      diagonal fun _ => ((x / hsq k' : ℝ) : ℂ) := by
    intro x
    rw [hD, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [div_eq_mul_inv]
  have hfacts := fun i => green_kbox hb r hr j i k' hk' hpos
  refine ⟨Matrix.isDiag_diagonal _, ?_, ?_, ?_⟩
  · rw [hc]
    exact diag_le_diag fun i => (hfacts i).1
  · rw [hc]
    exact diag_le_diag fun i => (hfacts i).2.1
  · rw [hD, Matrix.diagonal_sub]
    refine Lib.Misc.mnorm_le (by unfold greenC; have := conjConst_nonneg r; have := greenE_nonneg r; positivity)
      fun i i' => ?_
    by_cases h : i = i'
    · subst h
      simp only [diagonal_apply_eq]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hfacts i).2.2
    · simp only [diagonal_apply_ne _ h, norm_zero]
      unfold greenC
      have := conjConst_nonneg r
      have := greenE_nonneg r
      positivity

end YMFlow.M1.Symbols
