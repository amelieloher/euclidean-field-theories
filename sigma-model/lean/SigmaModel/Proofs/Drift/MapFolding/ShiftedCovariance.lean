module

public import SigmaModel.Proofs.Drift.MapFolding.GaussianSlots
public import SigmaModel.Proofs.Drift.MapFolding.WickCancellation

/-!
# Shifted connected moments at L2300 and L2435

Expand the means in the two products separately. Centering and integration
then leave only the pairings with a joining covariance.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

open Classical in
private theorem centered_shifted_product {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ)
    (A : Finset J) (a : J → κ) (v : J → ℝ) (z : κ → ℝ) :
    let μ := gaussianCoords 0 S
    let p (x : κ → ℝ) := ∏ j ∈ A, (x (a j) + v j)
    let q (U : Finset J) (x : κ → ℝ) := ∏ j ∈ U, x (a j)
    p z - (∫ x, p x ∂μ) =
      ∑ U ∈ A.powerset, (∏ j ∈ A \ U, v j) * (q U z - (∫ x, q U x ∂μ)) := by
  classical
  intro μ p q
  let c (U : Finset J) := ∏ j ∈ A \ U, v j
  have hp (x : κ → ℝ) : p x = ∑ U ∈ A.powerset, c U * q U x := by
    change (∏ j ∈ A, (x (a j) + v j)) = _
    rw [prod_add]
    exact sum_congr rfl fun U _ => mul_comm _ _
  rw [hp z]
  have hi : ∫ x, p x ∂μ = ∑ U ∈ A.powerset, c U * (∫ x, q U x ∂μ) := by
    simp_rw [hp]
    rw [integral_finsetSum _ (fun U _ => (integrable_coordProduct S a U).const_mul _)]
    exact sum_congr rfl fun U _ => integral_const_mul _ _
  rw [hi, ← sum_sub_distrib]
  exact sum_congr rfl fun U _ => (mul_sub _ _ _).symm

open Classical in
/-- The covariance of two shifted products is a finite sum of connected Wick terms. -/
theorem shifted_coord_covariance {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A B : Finset J) (hAB : Disjoint A B) (a : J → κ) (v : J → ℝ) :
    let μ := gaussianCoords 0 S
    let p (x : κ → ℝ) := ∏ j ∈ A, (x (a j) + v j)
    let q (x : κ → ℝ) := ∏ j ∈ B, (x (a j) + v j)
    (∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ) =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset,
        (∏ j ∈ (A \ U) ∪ (B \ V), v j) *
        ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
          (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π := by
  classical
  intro μ p q
  let vA (U : Finset J) := ∏ j ∈ A \ U, v j
  let vB (V : Finset J) := ∏ j ∈ B \ V, v j
  let f (U : Finset J) (z : κ → ℝ) := ∏ j ∈ U, z (a j)
  let g (U : Finset J) (z : κ → ℝ) := f U z - ∫ x, f U x ∂μ
  have hset (U V : Finset J) (hU : U ∈ A.powerset) (hV : V ∈ B.powerset) :
      Disjoint U V := hAB.mono (mem_powerset.mp hU) (mem_powerset.mp hV)
  have hprod (z : κ → ℝ) : (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset, (vA U * vB V) * (g U z * g V z) := by
    rw [centered_shifted_product S A a v z, centered_shifted_product S B a v z,
      sum_mul]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun V _ => by
      change (vA U * g U z) * (vB V * g V z) = _
      ring
  have hi (U V : Finset J) (hU : U ∈ A.powerset) (hV : V ∈ B.powerset) :
      Integrable (fun z => (vA U * vB V) * (g U z * g V z)) μ :=
    (centered_coord_pair S hS U V (hset U V hU hV) a).1.const_mul _
  simp_rw [hprod]
  rw [integral_finsetSum A.powerset (fun U hU =>
    integrable_finsetSum _ (fun V hV => hi U V hU hV))]
  refine sum_congr rfl fun U hU => ?_
  rw [integral_finsetSum _ (fun V hV => hi U V hU hV)]
  refine sum_congr rfl fun V hV => ?_
  rw [integral_const_mul, (centered_coord_pair S hS U V (hset U V hU hV) a).2,
    prod_union (hAB.mono sdiff_subset sdiff_subset)]

end SigmaModel.DriftMapFold
