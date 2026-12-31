module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# The mixed precision expansion, L1911 and L2225–2228.
The exact inverse differs from its first two terms by two radial factors.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

theorem inverse_two_terms {X : Type} [Fintype X] [DecidableEq X]
    (H E : Matrix X X ℝ) (hH : IsUnit H.det) (hN : IsUnit (H+E).det) :
    (H+E)⁻¹ - (H⁻¹-H⁻¹*E*H⁻¹) = H⁻¹*E*H⁻¹*E*(H+E)⁻¹ := by
  have h₁ : H⁻¹ - (H+E)⁻¹ = H⁻¹*E*(H+E)⁻¹ := by
    have h : H⁻¹ * (H+E) * (H+E)⁻¹ = H⁻¹ := by
      rw [mul_assoc, Matrix.mul_nonsing_inv _ hN, mul_one]
    rw [mul_add, Matrix.nonsing_inv_mul _ hH, add_mul, one_mul] at h
    calc
      H⁻¹ - (H+E)⁻¹ = ((H+E)⁻¹ + H⁻¹*E*(H+E)⁻¹) - (H+E)⁻¹ := by rw [h]
      _ = _ := by abel
  calc
    _ = H⁻¹*E*H⁻¹ - (H⁻¹ - (H+E)⁻¹) := by abel
    _ = H⁻¹*E*H⁻¹ - H⁻¹*E*(H+E)⁻¹ := by rw [h₁]
    _ = H⁻¹*E*(H⁻¹ - (H+E)⁻¹) := by noncomm_ring
    _ = _ := by rw [h₁]; noncomm_ring

end SigmaModel.DriftFoldedJets
