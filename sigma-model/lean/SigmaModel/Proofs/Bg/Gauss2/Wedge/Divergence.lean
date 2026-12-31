module

public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # WedgeDivergence

Formalizes L4334–L4343.

-/

public section

open Finset

namespace SigmaModel.Bg

theorem WedgeDivergence.proof : WedgeDivergence.Stmt := by
  intro A ι _ _ _ F E s ibp C ψ hC
  have key : ∀ b, E (∑ a, C a b * F.R a (ψ b)) = E (F.div s (fun a => C a b) * ψ b) := by
    intro b
    simp only [CoefficientFrame.div, sum_mul, map_sum]
    refine sum_congr rfl fun a _ => ?_
    have := ibp a (C a b * ψ b)
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul] at this
    rw [show (C a b * s a - F.R a (C a b)) * ψ b =
      C a b * ψ b * s a - ψ b * F.R a (C a b) by ring,
      map_sub]; linarith
  have h1 : (1 / 2 : ℝ) • ∑ a, ∑ b, C a b * F.exterior ψ a b
      = ∑ b, ∑ a, C a b * F.R a (ψ b)
        + (1 / 2 : ℝ) • ∑ a, ∑ b, C a b * ∑ l, F.c a b l • ψ l := by
    have e1 : ∑ a, ∑ b, C a b * F.R b (ψ a) = - ∑ b, ∑ a, C a b * F.R a (ψ b) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun b _ => by rw [hC a b]; ring
    have e2 : ∑ a, ∑ b, C a b * F.R a (ψ b) = ∑ b, ∑ a, C a b * F.R a (ψ b) := sum_comm
    simp only [CoefficientFrame.exterior, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, e1, e2]
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_add, smul_smul]; norm_num
  have h2 : ∑ a, ∑ b, C a b * ∑ l, F.c a b l • ψ l = ∑ l, (∑ a, ∑ b, F.c a b l • C a b) * ψ l := by
    simp only [mul_sum, sum_mul]
    rw [show (∑ a, ∑ b, ∑ l, C a b * F.c a b l • ψ l) =
      ∑ a, ∑ l, ∑ b, C a b * F.c a b l • ψ l from
      sum_congr rfl fun a _ => sum_comm, sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp
  rw [h1, h2, map_add, map_sum, sum_congr rfl fun b _ => key b, ← map_sum, ← map_add]
  congr 1
  simp only [CoefficientFrame.divTwo, add_mul, sum_add_distrib, smul_mul_assoc, ← smul_sum]

end SigmaModel.Bg
