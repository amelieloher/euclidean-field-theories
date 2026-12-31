module

public import SigmaModel.Statements.Drift.FiniteParts
import Mathlib.Tactic.Ring

/-! # Coordinate quadratic forms for DriftFiniteJointLaplace, L2217–2224 -/

public section

namespace SigmaModel.DriftFiniteJoint

open scoped Matrix Kronecker
open Matrix

theorem quadratic_components {X : Type} [Fintype X] {d : ℕ}
    (K : Matrix X X ℝ) (u : X → Amb d) :
    driftFiniteQuadratic K u =
      (∑ i : Fin d, (fun x => u x i) ⬝ᵥ (K *ᵥ fun x => u x i)) / 2 := by
  unfold driftFiniteQuadratic
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVec, dotProduct,
    Finset.mul_sum]
  congr 1
  calc
    _ = ∑ x, ∑ i : Fin d, ∑ y, K x y * (u x i * u y i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

theorem kronecker_components {X : Type} [Fintype X] {d : ℕ}
    (K : Matrix X X ℝ) (z : X × Fin d → ℝ) :
    z ⬝ᵥ ((K ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ z) =
      ∑ i : Fin d, (fun x => z (x,i)) ⬝ᵥ (K *ᵥ fun x => z (x,i)) := by
  classical
  have h (x : X) (i : Fin d) :
      ((K ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ z) (x,i) =
        ∑ y, K x y * z (y,i) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ => by
      simp [one_apply, mul_ite, ite_mul, eq_comm (a := i)]
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [h]
  rw [Finset.sum_comm]
  rfl

end SigmaModel.DriftFiniteJoint
