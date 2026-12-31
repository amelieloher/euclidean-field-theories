module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reindexing finite supported sums and products

Used for the literal coefficients, guards, and cutoffs at P2:L1136–1166,
P2:L1769 and P2:L2176.
-/

public section

namespace SigmaModel.HistoryObservationMatch

/-- Discard terms equal to one outside the indicated subtype. -/
theorem prod_supported {α M : Type*} [Fintype α] [CommMonoid M]
    (D : α → Prop) [DecidablePred D] (f : α → M)
    (hf : ∀ x, ¬D x → f x = 1) :
    ∏ x, f x = ∏ x : Subtype D, f x := by
  rw [← Finset.prod_subtype (Finset.univ.filter D) (by simp) f]
  symm
  exact Finset.prod_subset (Finset.filter_subset _ _) (by simpa using hf)

/-- Discard terms equal to zero outside the indicated subtype. -/
theorem sum_supported {α M : Type*} [Fintype α] [AddCommMonoid M]
    (D : α → Prop) [DecidablePred D] (f : α → M)
    (hf : ∀ x, ¬D x → f x = 0) :
    ∑ x, f x = ∑ x : Subtype D, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter D) (by simp) f]
  symm
  exact Finset.sum_subset (Finset.filter_subset _ _) (by simpa using hf)

end SigmaModel.HistoryObservationMatch
