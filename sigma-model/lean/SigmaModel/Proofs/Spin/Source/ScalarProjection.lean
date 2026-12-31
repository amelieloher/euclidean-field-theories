module

public import SigmaModel.Proofs.Spin.Source.HarmonicPolynomial

/-!
# Scalar projections of the harmonic polynomials
L3483–L3489. The coordinate functionals and the longitudinal projection
are bounded linear observables of the same polynomial expansion.
-/

public section

namespace SigmaModel.SpinSource

open Bg

/-- Project an ordered tensor coefficient family through a bounded linear functional. -/
theorem scalar_polynomial_projection {I : Type} [Fintype I] {n l m : ℕ}
    (L : Tensor n l →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (A : (Fin l → Fin n) → (Fin m → I) → ℝ)
    (dist : I → I → ℝ) (η : ℝ) (o : I) (N : ℝ)
    (hA : ∀ j, spinWickAnchor dist η o (A j) ≤ N) :
    ∃ B : (Fin m → I) → ℝ,
      (∀ z, spinWickEval B z = L (vectorWickEval A z)) ∧
      spinWickAnchor dist η o B ≤ (Fintype.card (Fin l → Fin n) : ℝ) * N := by
  classical
  let a (j : Fin l → Fin n) := L (EuclideanSpace.single j 1)
  let B (v : Fin m → I) := ∑ j, a j * A j v
  have ha (j : Fin l → Fin n) : |a j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (by simpa using hL)
  refine ⟨B, ?_, ?_⟩
  · intro z
    have he : vectorWickEval A z =
        ∑ j, spinWickEval (A j) z • (EuclideanSpace.single j 1 : Tensor n l) := by
      ext j
      simp [vectorWickEval, EuclideanSpace.single, Pi.single_apply]
    rw [he, map_sum]
    simp only [spinWickEval, B, Finset.sum_mul, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl fun v _ => by dsimp only [a]; ring
  · unfold spinWickAnchor
    calc
      _ ≤ ∑ v, (∑ j, |A j v|) * Real.exp (η * ∑ i, dist o (v i)) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (ha j)
      _ = ∑ j, spinWickAnchor dist η o (A j) := by
        simp only [spinWickAnchor, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ ≤ _ := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l → Fin n)))
          (fun j _ => hA j)

end SigmaModel.SpinSource
