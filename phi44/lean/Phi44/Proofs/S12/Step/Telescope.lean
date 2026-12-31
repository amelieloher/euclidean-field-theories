module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum

/-! The two geometric sums in Step 1, paper lines 4372–4377. -/

public section

open scoped BigOperators

namespace Phi44.Proofs.S12Step

private theorem recent_size {q : ℝ} (hq : 1 < q) (δ : ℕ → ℝ)
    {m : ℕ} (hδ : ∀ i < m, δ i ≤ q * δ (i + 1)) (i : ℕ) (hi : i ≤ m) :
    δ i ≤ q ^ (m - i) * δ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left]
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have he : i + (d + 1) = i + 1 + d := by omega
    rw [he] at hδ ⊢
    calc
      δ i ≤ q * δ (i + 1) := hδ i (by omega)
      _ ≤ q * (q ^ d * δ (i + 1 + d)) :=
        mul_le_mul_of_nonneg_left (ih (i + 1) hδ (by omega)) (by linarith)
      _ = q ^ (d + 1) * δ (i + 1 + d) := by rw [pow_succ']; ring

private theorem geom_prefix_le {q : ℝ} (hq : 1 < q) (d : ℕ) :
    (∑ i ∈ Finset.range d, q ^ (d - i)) ≤ q / (q - 1) * q ^ d := by
  have he : (∑ i ∈ Finset.range d, q ^ (d - i)) =
      q * ∑ i ∈ Finset.range d, q ^ i := by
    rw [← Finset.sum_range_reflect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt := Finset.mem_range.mp hi
    rw [show d - (d - 1 - i) = i + 1 by omega, pow_succ']
  rw [he, geom_sum_eq hq.ne', div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)

/-- Sum the earlier sizes and their squares with constants independent of the lag. -/
theorem recent_size_sums {q : ℝ} (hq : 1 < q) (δ : ℕ → ℝ)
    {a m : ℕ} (ham : a ≤ m) (hpos : ∀ i ≤ m, 0 ≤ δ i)
    (hδ : ∀ i < m, δ i ≤ q * δ (i + 1)) :
    δ a ≤ q ^ (m - a) * δ m ∧
    (∑ i ∈ Finset.range (m - a), δ (a + i)) ≤ q / (q - 1) * q ^ (m - a) * δ m ∧
    (∑ i ∈ Finset.range (m - a), δ (a + i) ^ 2) ≤
      q ^ 2 / (q ^ 2 - 1) * (q ^ (m - a) * δ m) ^ 2 := by
  refine ⟨recent_size hq δ hδ a ham, ?_, ?_⟩
  · calc
      _ ≤ ∑ i ∈ Finset.range (m - a), q ^ (m - a - i) * δ m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := Finset.mem_range.mp hi
        rw [Nat.sub_sub]
        exact recent_size hq δ hδ (a + i) (by omega)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (geom_prefix_le hq _) (hpos m le_rfl)
  · have hq₂ : 1 < q ^ 2 := by nlinarith
    calc
      _ ≤ ∑ i ∈ Finset.range (m - a), (q ^ 2) ^ (m - a - i) * δ m ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := Finset.mem_range.mp hi
        rw [Nat.sub_sub, ← pow_right_comm, ← mul_pow]
        exact pow_le_pow_left₀ (hpos _ (by omega))
          (recent_size hq δ hδ (a + i) (by omega)) 2
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_pow, pow_right_comm q (m - a) 2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (geom_prefix_le hq₂ _) (sq_nonneg _)

end Phi44.Proofs.S12Step
