module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Telescoping singleton insertions, P2:L2182–2185

Bounds on individual insertions sum to a bound for insertion of a finite set.
-/

public section

namespace SigmaModel.HistoryLogIncrement

/-- Sum the distance bounds for inserting each element of a finite set. -/
theorem dist_finset_union_le_sum {S V : Type*} [DecidableEq S] [PseudoMetricSpace V]
    (f : Finset S → V) (W : S → ℝ) (h : ∀ T x, dist (f T) (f (insert x T)) ≤ W x)
    (U T : Finset S) :
    dist (f T) (f (T ∪ U)) ≤ ∑ x ∈ U, W x := by
  induction U using Finset.induction_on generalizing T with
  | empty => simp
  | insert x U hx ih =>
    have he : insert x T ∪ U = T ∪ insert x U := by ext y; simp
    rw [Finset.sum_insert hx, ← he]
    exact (dist_triangle _ (f (insert x T)) _).trans (add_le_add (h T x) (ih (insert x T)))

end SigmaModel.HistoryLogIncrement
