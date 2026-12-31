module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin

/-!
# Products of nonnegative sums

A product of sums over finitely many indices can be expanded as a sum
over all simultaneous choices.
-/

public section

open scoped ENNReal

namespace KPZ

/-- A product of finitely many nonnegative sums expands over all choices. -/
theorem tsum_prod_fin {α : Type*} {n : ℕ} (f : Fin n → α → ℝ≥0∞) :
    (∑' u : Fin n → α, ∏ i, f i (u i)) = ∏ i, ∑' x, f i x := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun a (b : Fin n → α) => f 0 a * ∏ i, f i.succ (b i))]
    simp_rw [ENNReal.tsum_mul_left, ih (fun i => f i.succ), ENNReal.tsum_mul_right]

end KPZ
