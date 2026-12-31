module

public import SigmaModel.Statements.Bg.Lattice.SumComparison

/-!
# Abel and geometric sum bounds

`AbelBound` is the summation by parts at L2708–L2710.
`GeometricSumComparison` gives the geometric error bound at L2652–L2654.

-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

theorem AbelBound.proof : AbelBound.Stmt := by
  intro N D u w _hD hu
  rw [show (∑ i ∈ Finset.range (N + 1), u i * w i) =
      (∑ i ∈ Finset.range (N + 1), u i • w i) by rfl, Finset.sum_range_by_parts']
  simp only [Nat.add_sub_cancel, smul_eq_mul]
  have hb : ∀ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range (i + 1), u j) * (w (i + 1) - w i)| ≤
        D * |w (i + 1) - w i| := by
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu _ (Nat.succ_le_succ
      (Nat.le_of_lt (Finset.mem_range.mp hi)))) (abs_nonneg _)
  rw [mul_add, Finset.mul_sum]
  have htriangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le a b
  refine (htriangle _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu _ le_rfl) (abs_nonneg _)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)

theorem GeometricSumComparison.proof : GeometricSumComparison.Stmt := by
  intro ρ a hρ hρ' ha N b hb
  calc
    (∑ i ∈ Finset.range N, ρ ^ i / b i) ≤ ∑ i ∈ Finset.range N, a⁻¹ * ρ ^ i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (pow_nonneg hρ _) ha (hb _ (Finset.mem_range.mp hi))
    _ = a⁻¹ * ∑ i ∈ Finset.range N, ρ ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ a⁻¹ * ∑' i : ℕ, ρ ^ i := by
      gcongr
      exact (summable_geometric_of_lt_one hρ hρ').sum_le_tsum _
        (fun i _ => pow_nonneg hρ i)
    _ = a⁻¹ / (1 - ρ) := by rw [tsum_geometric_of_lt_one hρ hρ', div_eq_mul_inv]

end SigmaModel.Bg
