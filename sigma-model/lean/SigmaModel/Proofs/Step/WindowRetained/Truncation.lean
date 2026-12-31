module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Regroup the finite convolution of retained orders, LowWindowRetainedBound,
L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Finset Classical

/-- Truncating the antidiagonal convolution is exactly filtering the product of the
two retained order sets by their sum. -/
theorem sum_antidiagonal_lt {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ × ℕ → A) :
    (∑ j ∈ range N, ∑ p ∈ antidiagonal j, f p) =
      ∑ p ∈ ((range N) ×ˢ (range N)).filter (fun p => p.1 + p.2 < N), f p := by
  let C := ((range N) ×ˢ (range N)).filter (fun p => p.1 + p.2 < N)
  have he (j : ℕ) (hj : j ∈ range N) :
      antidiagonal j = C.filter (fun p => p.1 + p.2 = j) := by
    ext p
    simp only [C, mem_antidiagonal, mem_filter, mem_product, mem_range] at *
    omega
  calc
    _ = ∑ j ∈ range N, ∑ p ∈ C, if p.1 + p.2 = j then f p else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [he j hj, sum_filter]
    _ = ∑ p ∈ C, ∑ j ∈ range N, if p.1 + p.2 = j then f p else 0 := sum_comm
    _ = ∑ p ∈ C, f p := by
      apply sum_congr rfl
      intro p hp
      rw [sum_eq_single (p.1 + p.2)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h
        exact (h (mem_range.mpr (mem_filter.mp hp).2)).elim

end SigmaModel.WindowRetained
