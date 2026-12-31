module

public import SigmaModel.Statements.Bg.Sphere.ZonalSmoothing
public import Mathlib.LinearAlgebra.Lagrange

/-!
# SignedDilations (L3277–L3279)

The interpolation argument is due to the paper's author.
-/

public section

namespace SigmaModel.Bg

open Polynomial in
theorem SignedDilations.proof : SignedDilations.Stmt := by
  classical
  intro m t ht
  let s : Finset (Fin (m + 1)) := Finset.univ
  refine ⟨fun a => (Lagrange.basis s t a).eval 0, ?_⟩
  intro k hk
  have hd : (X ^ k : ℝ[X]).degree < ↑s.card := by
    rw [degree_X_pow]
    exact_mod_cast (show k < s.card by simpa [s] using Nat.lt_succ_of_le hk)
  have he := congrArg (eval (0 : ℝ)) (Lagrange.eq_interpolate ht.injOn hd)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  simp only [eval_mul, eval_C, eval_pow, eval_X] at he
  simpa [s, mul_comm, zero_pow_eq] using he.symm

end SigmaModel.Bg
