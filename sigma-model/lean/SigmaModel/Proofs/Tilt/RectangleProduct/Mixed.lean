module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Finset.Piecewise

/-!
# Block mixed differences from site mixed differences

For TiltRectangleProduct (P2:L5314–5324, L5342–5351): a bound on the mixed difference of a
function for every pair of distinct sites gives the bound on the mixed difference between two
disjoint blocks of sites, by telescoping one site at a time.
-/

public section

namespace SigmaModel

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

private theorem site_block_mixed_le (U : (∀ i, X i) → ℝ) (k : ι → ι → ℝ)
    (h : ∀ (q : ∀ i, X i) (x y : ι) (v : X x) (w : X y), x ≠ y →
      |U (Function.update (Function.update q x v) y w) -
        U (Function.update q x v) - U (Function.update q y w) + U q| ≤ k x y)
    (x : ι) (v : X x) (T : Finset ι) (hx : x ∉ T) (q r : ∀ i, X i) :
    |U (Function.update (T.piecewise r q) x v) - U (T.piecewise r q) -
      U (Function.update q x v) + U q| ≤ ∑ z ∈ T, k x z := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert z T hz ih =>
    rw [Finset.mem_insert, not_or] at hx
    rw [Finset.piecewise_insert, Finset.sum_insert hz,
      Function.update_comm (Ne.symm hx.1)]
    refine le_trans ?_ (add_le_add (h (T.piecewise r q) x z v (r z) hx.1) (ih hx.2))
    refine le_of_eq_of_le (congrArg abs ?_) (abs_add_le _ _)
    ring

/-- If the mixed difference of `U` at any two distinct sites `x`, `y` is at most `k x y`, then the
mixed difference of `U` between two disjoint blocks `S`, `T` is at most the sum of `k` over
`S × T`. -/
theorem abs_block_mixed_difference_le (U : (∀ i, X i) → ℝ) (k : ι → ι → ℝ)
    (h : ∀ (q : ∀ i, X i) (x y : ι) (v : X x) (w : X y), x ≠ y →
      |U (Function.update (Function.update q x v) y w) -
        U (Function.update q x v) - U (Function.update q y w) + U q| ≤ k x y)
    (S T : Finset ι) (hST : Disjoint S T) (q p r : ∀ i, X i) :
    |U (S.piecewise p (T.piecewise r q)) - U (S.piecewise p q) -
      U (T.piecewise r q) + U q| ≤ ∑ y ∈ S, ∑ z ∈ T, k y z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
    rw [Finset.disjoint_insert_left] at hST
    have hcomm : S.piecewise p (T.piecewise r q) = T.piecewise r (S.piecewise p q) := by
      funext i
      by_cases hS : i ∈ S
      · have hT : i ∉ T := Finset.disjoint_left.mp hST.2 hS
        simp [hS, hT]
      · by_cases hT : i ∈ T <;> simp [hS, hT]
    have h1 := site_block_mixed_le U k h y (p y) T hST.1 (S.piecewise p q) r
    rw [← hcomm] at h1
    rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hy]
    refine le_trans ?_ (add_le_add h1 (ih hST.2))
    refine le_of_eq_of_le (congrArg abs ?_) (abs_add_le _ _)
    ring

end SigmaModel
