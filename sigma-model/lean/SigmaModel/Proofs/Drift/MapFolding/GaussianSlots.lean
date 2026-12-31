module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Connected

/-!
# Wick expansion of labelled slots in `DriftMapFolding`

L2257–L2262 and L2435. Choosing the Gaussian slots leaves a product of
linear factors. Pairings act on the chosen labels with repetitions retained.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

theorem shifted_coord_moment {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : Finset J) (a : J → κ) (v : J → ℝ) :
    (∫ z, ∏ j ∈ A, (z (a j) + v j) ∂gaussianCoords 0 S) =
      ∑ U ∈ A.powerset, (∏ j ∈ A \ U, v j) *
        sumWeights (blockWeight S a) U := by
  classical
  have he (z : κ → ℝ) : (∏ j ∈ A, (z (a j) + v j)) =
      ∑ U ∈ A.powerset, (∏ j ∈ A \ U, v j) * ∏ j ∈ U, z (a j) := by
    rw [prod_add]
    exact sum_congr rfl fun U _ => mul_comm _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun U _ => (integrable_coordProduct S a U).const_mul _)]
  apply sum_congr rfl
  intro U _
  rw [integral_const_mul]
  exact congrArg (_ * ·) (moment S hS a U)

end SigmaModel.DriftMapFold
