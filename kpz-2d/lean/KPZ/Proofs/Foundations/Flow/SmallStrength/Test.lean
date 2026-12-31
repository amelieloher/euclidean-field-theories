module

public import KPZ.Statements.Foundations.Value
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Exponential tests for the value at two centres
-/

namespace KPZ.Foundations.SmallStrengthProof

public noncomputable section

/-- Linear functional for the signed difference of two centre values. -/
@[expose] def signedDifference (a : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  a • ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (1 : Fin 2))

theorem signedDifference_apply (a : ℝ) (z : Fin 2 → ℝ) :
    signedDifference a z = a * (z 0 - z 1) := rfl

theorem exp_test_contDiff (A : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    ContDiff ℝ 3 (Real.exp ∘ A) :=
  Real.contDiff_exp.comp A.contDiff

theorem exp_test_growth (A : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    ∃ C N : ℝ, ∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j (Real.exp ∘ A) z‖ ≤
      C * Real.exp (N * ‖z‖) := by
  refine ⟨max 1 ‖A‖ ^ 3, ‖A‖, ?_⟩
  intro j hj z
  rw [A.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞)) Real.contDiff_exp z (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j Real.exp (A z)‖ * ∏ _ : Fin j, ‖A‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ max 1 ‖A‖ ^ 3 * Real.exp (‖A‖ * ‖z‖) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have he : iteratedDeriv j Real.exp = Real.exp := by
        simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul j 1
      rw [he, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      gcongr
      · exact (pow_le_pow_left₀ (norm_nonneg A) (le_max_right 1 _) _).trans
          (pow_le_pow_right₀ (le_max_left 1 _) hj)
      · exact (le_abs_self _).trans (A.le_opNorm z)

theorem exp_test_first (A : (Fin 2 → ℝ) →L[ℝ] ℝ) (z u : Fin 2 → ℝ) :
    fderiv ℝ (Real.exp ∘ A) z u = Real.exp (A z) * A u := by
  change fderiv ℝ (fun x => Real.exp (A x)) z u = _
  rw [(A.hasFDerivAt.exp).fderiv]
  rfl

theorem exp_test_second (A : (Fin 2 → ℝ) →L[ℝ] ℝ) (z : Fin 2 → ℝ)
    (u : Fin 2 → (Fin 2 → ℝ)) :
    iteratedFDeriv ℝ 2 (Real.exp ∘ A) z u = Real.exp (A z) * (A (u 0) * A (u 1)) := by
  have he : iteratedDeriv 2 Real.exp = Real.exp := by
    simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul 2 1
  rw [A.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞)) Real.contDiff_exp z (by simp)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h := (iteratedFDeriv ℝ 2 Real.exp (A z)).map_smul_univ
    (fun i => A (u i)) (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h, ← iteratedDeriv_eq_iteratedFDeriv, he, Fin.prod_univ_two, mul_comm]

end

end KPZ.Foundations.SmallStrengthProof
