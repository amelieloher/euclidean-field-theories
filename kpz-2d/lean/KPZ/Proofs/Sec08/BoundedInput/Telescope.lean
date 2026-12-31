module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The inverse mass moment from a finite sequence of removal ratios. -/

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace KPZ.BoundedInputProof

/-- The product of nonnegative terms is at most the sum of their powers of order
equal to the number of terms. -/
private theorem prod_le_sum_pow {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ≥0∞) :
    (∏ j ∈ Finset.range n, f j) ≤ ∑ j ∈ Finset.range n, f j ^ n := by
  let s := Finset.range n
  let m := s.sup f
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup s hs f
  calc
    _ ≤ ∏ _j ∈ s, m := Finset.prod_le_prod fun j hj => Finset.le_sup hj
    _ = m ^ n := by simp only [Finset.prod_const, Finset.card_range, s]
    _ ≤ _ := by
      change m ^ n ≤ ∑ j ∈ s, f j ^ n
      change m = f j at hj'
      rw [hj']
      exact Finset.single_le_sum (f := fun j => f j ^ n) (fun _ _ => zero_le) hj

/-- Bound the first inverse moment of the initial mass using inverse moments of
order equal to the number of successive removals. -/
public theorem inverse_telescope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℝ≥0∞} (hM : ∀ i, Measurable (M i))
    {n : ℕ} (hn : 0 < n) (hfin : ∀ i, ∀ᵐ ω ∂P, M i ω ≠ 0 ∧ M i ω ≠ ⊤)
    (hlast : ∀ᵐ ω ∂P, M n ω = 1) {C : ℝ≥0∞}
    (hstep : ∀ j < n, ∫⁻ ω, (M j ω / M (j + 1) ω) ^ (-(n : ℝ)) ∂P ≤ C) :
    ∫⁻ ω, (M 0 ω)⁻¹ ∂P ≤ (n : ℝ≥0∞) * C := by
  let f (j : ℕ) (ω : Ω) := M (j + 1) ω / M j ω
  have hi (j : ℕ) : ∀ᵐ ω ∂P, f j ω ^ n = (M j ω / M (j + 1) ω) ^ (-(n : ℝ)) := by
    filter_upwards [hfin j, hfin (j + 1)] with ω hj hj'
    rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow,
      ENNReal.inv_div (Or.inl hj'.2) (Or.inl hj'.1)]
  have he : ∀ᵐ ω ∂P, (M 0 ω)⁻¹ = ∏ j ∈ Finset.range n, f j ω := by
    filter_upwards [ae_all_iff.2 hfin, hlast] with ω hω hL
    have H (k : ℕ) : (∏ j ∈ Finset.range k, f j ω) = M k ω / M 0 ω := by
      induction k with
      | zero => rw [Finset.prod_range_zero, ENNReal.div_self (hω 0).1 (hω 0).2]
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        change M k ω / M 0 ω * (M (k + 1) ω / M k ω) = M (k + 1) ω / M 0 ω
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
          mul_assoc ((M 0 ω)⁻¹), ENNReal.mul_inv_cancel (hω k).1 (hω k).2, mul_one,
          ENNReal.div_eq_inv_mul]
    rw [H n, hL, one_div]
  calc
    _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range n, f j ω ^ n ∂P := lintegral_mono_ae (by
      filter_upwards [he] with ω hω
      rw [hω]
      exact prod_le_sum_pow hn _)
    _ = ∑ j ∈ Finset.range n, ∫⁻ ω, f j ω ^ n ∂P :=
      lintegral_finsetSum' _ fun j _ => ((hM (j + 1)).div (hM j)).aemeasurable.pow_const _
    _ ≤ ∑ _j ∈ Finset.range n, C := Finset.sum_le_sum fun j hj =>
      (lintegral_congr_ae (hi j)).le.trans (hstep j (Finset.mem_range.mp hj))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end KPZ.BoundedInputProof
