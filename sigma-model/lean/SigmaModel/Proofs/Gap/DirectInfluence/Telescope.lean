module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Telescoping one-site and mixed increments

General lemmas for `GapDirectInfluence` (P2:L5780–5781). A function of an array whose
one-site increments are at most `C` changes by at most `C` times the number of replaced sites.
If its mixed increments at the sites `x ≠ y` are at most `K x y`, then the mixed difference of
the replacements on two disjoint sets is at most the sum of `K x y` over the two sets.
-/

public section

namespace SigmaModel.GapDirectInfluence

variable {I X : Type*} [DecidableEq I]

/-- Replacing the coordinates of a set one at a time. -/
theorem abs_piecewise_sub_le (f : (I → X) → ℝ) (C : ℝ)
    (h : ∀ q x u, |f (Function.update q x u) - f q| ≤ C) (s : Finset I) (a q : I → X) :
    |f (s.piecewise a q) - f q| ≤ C * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hj]
    have h1 := h (s.piecewise a q) j (a j)
    have h2 := abs_sub_le (f (Function.update (s.piecewise a q) j (a j)))
      (f (s.piecewise a q)) (f q)
    push_cast
    linarith

/-- The mixed difference of one site against the replacements on a set. -/
theorem abs_mixed_update_le (f : (I → X) → ℝ) (K : I → I → ℝ)
    (h : ∀ q x y u z, x ≠ y →
      |f (Function.update (Function.update q x u) y z) - f (Function.update q x u) -
        f (Function.update q y z) + f q| ≤ K x y)
    (x : I) (u : X) (T : Finset I) (hx : x ∉ T) (b q : I → X) :
    |f (T.piecewise b (Function.update q x u)) - f (Function.update q x u) -
      f (T.piecewise b q) + f q| ≤ ∑ y ∈ T, K x y := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [Finset.mem_insert, not_or] at hx
    have hcomm : T.piecewise b (Function.update q x u) =
        Function.update (T.piecewise b q) x u :=
      (Finset.update_piecewise_of_notMem T b q hx.2 u).symm
    have ih' := ih hx.2
    rw [hcomm] at ih'
    rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hy, hcomm]
    have h1 := h (T.piecewise b q) x y u (b y) hx.1
    rw [abs_le] at h1 ih' ⊢
    constructor <;> linarith [h1.1, h1.2, ih'.1, ih'.2]

/-- The mixed difference of the replacements on two disjoint sets. -/
theorem abs_mixed_piecewise_le (f : (I → X) → ℝ) (K : I → I → ℝ)
    (h : ∀ q x y u z, x ≠ y →
      |f (Function.update (Function.update q x u) y z) - f (Function.update q x u) -
        f (Function.update q y z) + f q| ≤ K x y)
    (A T : Finset I) (hAT : Disjoint A T) (a b q : I → X) :
    |f (T.piecewise b (A.piecewise a q)) - f (A.piecewise a q) -
      f (T.piecewise b q) + f q| ≤ ∑ x ∈ A, ∑ y ∈ T, K x y := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    rw [Finset.disjoint_insert_left] at hAT
    have h1 := abs_mixed_update_le f K h x (a x) T hAT.1 b (A.piecewise a q)
    have h2 := ih hAT.2
    rw [Finset.piecewise_insert, Finset.sum_insert hx]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SigmaModel.GapDirectInfluence
