module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Obs.Law.ObserveMass
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Gaussian comparison for `DriftFiniteJointLaplace`

Localization, splitting of the precision, and the integrated cumulants at L2217–L2224
and L2463–L2484.

Copied from this repository (sigma-model),
`SigmaModel/Proofs/Drift/FiniteExpansion/Joint.lean`.

-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftFiniteJoint

/-- Complete the square with the fine precision and the prediction from the coarse field. -/
theorem complete_square {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (u : X → ℝ) (v : Y → ℝ)
    (hA : (K + Qᵀ * Q).PosDef) :
    let A := K + Qᵀ * Q
    let P := A⁻¹ * Qᵀ
    let p := P *ᵥ v
    let S := 1 - Q * P
    u ⬝ᵥ (K *ᵥ u) + (v - Q *ᵥ u) ⬝ᵥ (v - Q *ᵥ u) =
      (u - p) ⬝ᵥ (A *ᵥ (u - p)) + v ⬝ᵥ (S *ᵥ v) := by
  intro A P p S
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hp : A *ᵥ p = Qᵀ *ᵥ v := by
    dsimp only [P, p]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mul]
  have hsym : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hc : p ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ p) := by
    simpa only [hsym] using Matrix.dotProduct_transpose_mulVec A p u
  have hS : S *ᵥ v = v - Q *ᵥ p := by
    simp only [S, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, p]
  have hK : A *ᵥ u = K *ᵥ u + Qᵀ *ᵥ (Q *ᵥ u) := by
    simp only [A, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  simp only [hS, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hc, hp, hK, dotProduct_add]
  simp only [Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct_comm (Q *ᵥ u) v]
  ring

end SigmaModel.DriftFiniteJoint
