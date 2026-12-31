module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic

/-!
# b.laguerre

`u.s1415.initial` uses the polynomial in L6395–L6398 and its positive simple zeros in
L6420–L6426. The parameter `a = n/2` is positive, including for `n = 1`.
Orthogonality uses the Rodrigues formula with weight `exp (-u) * u ^ (a - 1)`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace SigmaModel.Bg

/-- The polynomial of L6396, with general positive shape parameter `a`. At `N = 0`
the finite formula is the constant one. -/
noncomputable def laguerreFactor (a : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N + 1),
    C (((-1 : ℝ) ^ k * N.descFactorial k) /
      ((k.factorial : ℝ) * (4 * (N : ℝ)) ^ k *
        ∏ j ∈ Finset.range k, (a + (j : ℝ)))) * X ^ k

/-- Degree and positive simple roots of the polynomial with parameters `a, N`. -/
def Laguerre.Stmt : Prop :=
  ∀ (a : ℝ) (N : ℕ), 0 < a →
    let p := laguerreFactor a N
    p ≠ 0 ∧ p.natDegree = N ∧ p.roots.card = N ∧ p.roots.Nodup ∧ ∀ x ∈ p.roots, 0 < x

end SigmaModel.Bg
