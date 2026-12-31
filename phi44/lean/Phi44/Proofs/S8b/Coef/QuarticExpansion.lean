module

public import Phi44.Defs.S8a.StepObjects
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# The fourth derivative in the definition of `N_m`

The permutation sum resolves the derivative in paper line 1794 into the four
external factors used in Step 1 of Proposition 8.12.
-/

open Matrix

namespace Phi44.Proofs

private noncomputable def coef_rowCLM {ι κ : Type*} [Fintype κ]
    (J : Matrix ι κ ℝ) (x : ι) : (κ → ℝ) →L[ℝ] ℝ :=
  ∑ y, J x y • ContinuousLinearMap.proj y

private theorem coef_rowCLM_apply {ι κ : Type*} [Fintype κ]
    (J : Matrix ι κ ℝ) (x : ι) (φ : κ → ℝ) :
    coef_rowCLM J x φ = (J *ᵥ φ) x := by
  simp [coef_rowCLM, mulVec, dotProduct]

private theorem coef_quartic_derivative {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix ι ι ℝ) (J : Matrix ι κ ℝ) (v : Fin 4 → κ → ℝ) :
    iteratedFDeriv ℝ 4 (fun φ => ∑ x, ∑ y, D x y * (J *ᵥ φ) x ^ 2 * (J *ᵥ φ) y ^ 2) 0 v =
      ∑ x, ∑ y, D x y * ∑ σ : Equiv.Perm (Fin 4),
        (J *ᵥ v (σ 0)) x * (J *ᵥ v (σ 1)) x * (J *ᵥ v (σ 2)) y * (J *ᵥ v (σ 3)) y := by
  let T (x y : ι) : (κ → ℝ) [×4]→L[ℝ] ℝ :=
    D x y • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 4) ℝ).compContinuousLinearMap
      ![coef_rowCLM J x, coef_rowCLM J x, coef_rowCLM J y, coef_rowCLM J y]
  have hT (x y : ι) (w : Fin 4 → κ → ℝ) : T x y w =
      D x y * ((J *ᵥ w 0) x * (J *ᵥ w 1) x * (J *ᵥ w 2) y * (J *ᵥ w 3) y) := by
    simp only [T, _root_.smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
      Fin.prod_univ_four]
    change D x y * (coef_rowCLM J x (w 0) * coef_rowCLM J x (w 1) *
      coef_rowCLM J y (w 2) * coef_rowCLM J y (w 3)) = _
    simp only [coef_rowCLM_apply]
  let U : (κ → ℝ) [×4]→L[ℝ] ℝ := ∑ x, ∑ y, T x y
  have hU (w : Fin 4 → κ → ℝ) : U w = ∑ x, ∑ y, T x y w := by simp [U]
  have hdiag : (fun φ => ∑ x, ∑ y, D x y * (J *ᵥ φ) x ^ 2 * (J *ᵥ φ) y ^ 2) =
      fun φ => U (fun _ => φ) := by
    funext φ
    rw [hU]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hT]
    ring
  rw [hdiag, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  simp_rw [hU, hT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Entrywise permutation formula for the quartic tensor in `e.beta`. -/
public theorem coef_stepN_entry (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (xs : Fin 4 → TorusSite N) :
    let J := condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)
    stepN b m N ν t xs =
      -(9 / 4) * ∑ x, ∑ y, stepDecrease b m N ν t 2 x y * ∑ σ : Equiv.Perm (Fin 4),
        J x (xs (σ 0)) * J x (xs (σ 1)) * J y (xs (σ 2)) * J y (xs (σ 3)) := by
  intro J
  rw [stepN, derivEntry, coef_quartic_derivative]
  simp only [mulVec_single_one, col_apply]
  rfl

end Phi44.Proofs
