module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Comparison of finite product laws after local replacements -/

open scoped ENNReal

namespace Phi44.Proofs.GPPSCluster

private theorem product_push_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (p : ∀ i, α i → ℝ≥0∞) (f : ∀ i, α i → β i) (H : (∀ i, β i) → ℝ≥0∞) :
    (∑ a : ∀ i, α i, (∏ i, p i (a i)) * H (fun i => f i (a i))) =
      ∑ b : ∀ i, β i, (∏ i, ∑ a : α i, if f i a = b i then p i a else 0) * H b := by
  classical
  conv_rhs =>
    enter [2, b, 1]
    rw [Fintype.prod_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hterm (b : ∀ i, β i) :
      (∏ i, if f i (a i) = b i then p i (a i) else 0) * H b =
        if (fun i => f i (a i)) = b then (∏ i, p i (a i)) * H (fun i => f i (a i)) else 0 := by
    split_ifs with h
    · subst b
      simp
    · obtain ⟨i, hi⟩ : ∃ i, f i (a i) ≠ b i := by
        by_contra! h'
        exact h (funext h')
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Coordinatewise lower bounds on the pushed-forward atom weights give
the corresponding product bound for every nonnegative test. -/
public theorem product_push_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (p : ∀ i, α i → ℝ≥0∞) (q : ∀ i, β i → ℝ≥0∞)
    (f : ∀ i, α i → β i) (d : ι → ℝ≥0∞)
    (h : ∀ i b, d i * (∑ a : α i, if f i a = b then p i a else 0) ≤ q i b)
    (H : (∀ i, β i) → ℝ≥0∞) :
    (∏ i, d i) * (∑ a : ∀ i, α i, (∏ i, p i (a i)) * H (fun i => f i (a i))) ≤
      ∑ b : ∀ i, β i, (∏ i, q i (b i)) * H b := by
  classical
  rw [product_push_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  exact mul_le_mul_left (Finset.prod_le_prod fun i _ => h i (b i)) _

end Phi44.Proofs.GPPSCluster
