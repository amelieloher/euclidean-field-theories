module

public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Directional derivatives and matrix tensor contractions

The change from covariance directions to coordinate derivatives at paper
lines 3712 and 3728.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

private theorem mulVec_single_sum {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (A : Matrix X Y ℝ) (y : Y) :
    A *ᵥ Pi.single y 1 = ∑ x, A x y • (Pi.single x 1 : X → ℝ) := by
  classical
  ext x
  simp [Matrix.col, Finset.sum_apply, Pi.single_apply, smul_eq_mul]

/-- A derivative evaluated in matrix columns is the contraction of its
coordinate entries. -/
theorem multilinear_matrix_directions {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {k : ℕ} (A : Matrix X Y ℝ)
    (D : (X → ℝ) [×k]→L[ℝ] ℝ) (y : Fin k → Y) :
    D (fun i => A *ᵥ Pi.single (y i) 1) =
      ∑ x : Fin k → X, D (fun i => Pi.single (x i) 1) * ∏ j, A (x j) (y j) := by
  simp_rw [mulVec_single_sum]
  change D.toMultilinearMap (fun i => ∑ x, A x (y i) • (Pi.single x 1 : X → ℝ)) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

/-- Writing the fourth derivative in coordinates produces the tensor
contraction in the Cameron–Martin formula. -/
theorem derivEntry_matrix_directions {N N' : ℕ} [NeZero N] [NeZero N'] {k : ℕ}
    (A : Matrix (TorusSite N) (TorusSite N') ℝ)
    (H : TorusField N → ℝ) (φ : TorusField N) (y : Fin k → TorusSite N') :
    iteratedFDeriv ℝ k H φ (fun i => A *ᵥ Pi.single (y i) 1) =
      contract (fun _ => A) (derivEntry k H φ) y :=
  multilinear_matrix_directions A _ y

end Phi44.Proofs.Cum
