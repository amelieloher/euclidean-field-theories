module

public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra
import Mathlib.Tactic.Ring

/-! # WedgePushForward

Formalizes L4328–L4332.

-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.Bg

theorem WedgePushForward.proof : WedgePushForward.Stmt := by
  intro ι κ _ B C hC i j
  let S := ∑ a, ∑ b, B i a * C a b * B j b
  have h₁ : (B * C * Bᵀ) i j = S := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, S]
    exact Finset.sum_comm
  have h₂ : (∑ a, ∑ b, C a b * (B i a * B j b)) = S := by
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h₃ : (∑ a, ∑ b, C a b * (B j a * B i b)) = -S := by
    rw [Finset.sum_comm]
    simp only [S, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [hC b a]
      ring
  rw [h₁]
  simp only [wedgeCoeffs, mul_sub, sum_sub_distrib, h₂, h₃]
  ring

end SigmaModel.Bg
