module

public import SigmaModel.Defs.Compact.Energy
import Mathlib.Tactic.Ring

/-! Pair-energy differences for the coefficient test of P2:L1186. -/

public section

namespace SigmaModel.CompactRemainder

open Compact Finset

/-- Only the symmetric part of a matrix contributes to a spin quadratic. -/
@[expose] noncomputable def symCoeff {X : Type*} (K : Matrix X X ℝ) (x y : X) : ℝ :=
  (K x y + K y x) / 2

theorem symCoeff_comm {X : Type*} (K : Matrix X X ℝ) (x y : X) :
    symCoeff K x y = symCoeff K y x := by
  simp only [symCoeff, add_comm]

theorem spinQuadratic_sym {X : Type*} [Fintype X] {n : ℕ}
    (K : Matrix X X ℝ) (q : Config X n) :
    spinQuadratic K q = (∑ x, ∑ y, symCoeff K x y *
      inner ℝ (q x : Amb n) (q y : Amb n)) / 2 := by
  have h : (∑ x, ∑ y, K y x * inner ℝ (q x : Amb n) (q y : Amb n)) =
      ∑ x, ∑ y, K x y * inner ℝ (q x : Amb n) (q y : Amb n) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [real_inner_comm (q y : Amb n) (q x : Amb n)]
  unfold spinQuadratic symCoeff
  simp_rw [add_div, add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div, h]
  ring

private theorem spinQuadratic_rectangle_term {X : Type*} [DecidableEq X] {n : ℕ}
    (e p : Sph n) (x y i j : X) (hxy : x ≠ y) :
    let q : Config X n := fun _ => e
    let qx := Function.update q x p
    let qy := Function.update q y p
    let qxy := Function.update qy x p
    inner ℝ (qxy i : Amb n) (qxy j : Amb n) -
      inner ℝ (qy i : Amb n) (qy j : Amb n) -
      (inner ℝ (qx i : Amb n) (qx j : Amb n) -
        inner ℝ (q i : Amb n) (q j : Amb n)) =
      (if i = x ∧ j = y then ‖(p : Amb n) - e‖ ^ 2 else 0) +
      (if i = y ∧ j = x then ‖(p : Amb n) - e‖ ^ 2 else 0) := by
  dsimp only
  have hn : ‖(p : Amb n) - e‖ ^ 2 =
      inner ℝ (p : Amb n) p - inner ℝ (p : Amb n) e -
        inner ℝ (e : Amb n) p + inner ℝ (e : Amb n) e := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [hn]
  by_cases hix : i = x <;> by_cases hiy : i = y <;>
    by_cases hjx : j = x <;> by_cases hjy : j = y <;>
    simp_all <;> ring

/-- The rectangle of two one-site changes reads the symmetric off-diagonal entry. -/
theorem spinQuadratic_rectangle {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (K : Matrix X X ℝ) (e p : Sph n) (x y : X) (hxy : x ≠ y) :
    let q : Config X n := fun _ => e
    let qx := Function.update q x p
    let qy := Function.update q y p
    let qxy := Function.update qy x p
    spinQuadratic K qxy - spinQuadratic K qy -
        (spinQuadratic K qx - spinQuadratic K q) =
      symCoeff K x y * ‖(p : Amb n) - e‖ ^ 2 := by
  dsimp only
  simp only [spinQuadratic, ← sub_div, ← sum_sub_distrib, ← mul_sub]
  simp_rw [spinQuadratic_rectangle_term e p x y _ _ hxy, mul_add, sum_add_distrib]
  simp [ite_and, mul_ite, symCoeff]
  ring

end SigmaModel.CompactRemainder
