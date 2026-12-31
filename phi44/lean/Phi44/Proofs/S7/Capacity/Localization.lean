module

public import Phi44.Defs.S7.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic form localization for the capacity

The partition identity and the form error used at paper lines 1093–1097.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_partition_identity {X I : Type*} [Fintype I]
    {τ : I → X → ℝ} {K : ℝ} (hτ : ∀ x, ∑ i, τ i x ^ 2 = K) (x y : X) :
    (∑ i, τ i x * τ i y) = K - (1 / 2) * ∑ i, (τ i x - τ i y) ^ 2 := by
  have he (i) : (τ i x - τ i y) ^ 2 = τ i x ^ 2 + τ i y ^ 2 - 2 * (τ i x * τ i y) := by
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hτ]
  ring

/-- The IMS identity with constant sum of squared cutoffs. -/
public theorem capacity_localization_identity {X I : Type*} [Fintype X] [Fintype I]
    (M : Matrix X X ℝ) (u : X → ℝ) (τ : I → X → ℝ) {K : ℝ}
    (hτ : ∀ x, ∑ i, τ i x ^ 2 = K) :
    (∑ i, (fun x => τ i x * u x) ⬝ᵥ (M *ᵥ (fun x => τ i x * u x))) =
      K * (u ⬝ᵥ (M *ᵥ u)) - (1 / 2) *
        ∑ y, ∑ x, (u x * M x y * u y) * ∑ i, (τ i x - τ i y) ^ 2 := by
  simp only [dot_mulVec_eq_sum_sum]
  calc
    _ = ∑ y, ∑ x, (u x * M x y * u y) * ∑ i, τ i x * τ i y := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [capacity_partition_identity hτ, mul_sub, sum_sub_distrib, mul_sum]
      congr 1 <;> (apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _; ring_nf)

/-- Upper localization bound obtained by discarding the auxiliary cutoff
against a nonnegative form. -/
public theorem capacity_localization_le {X I : Type*} [Fintype X] [Fintype I]
    (M : Matrix X X ℝ) (u : X → ℝ) (τ : Option I → X → ℝ) {K : ℝ}
    (hM : FormLE 0 M) (hτ : ∀ x, ∑ i, τ i x ^ 2 = K) :
    (∑ i : I, (fun x => τ (some i) x * u x) ⬝ᵥ (M *ᵥ (fun x => τ (some i) x * u x))) ≤
      K * (u ⬝ᵥ (M *ᵥ u)) + (1 / 2) *
        ∑ y, ∑ x, (|u x| * |M x y| * |u y|) * ∑ i, (τ i x - τ i y) ^ 2 := by
  have hnon := hM (fun x => τ none x * u x)
  simp only [zero_mulVec, dotProduct_zero] at hnon
  have h := capacity_localization_identity M u τ hτ
  rw [Fintype.sum_option] at h
  refine (le_add_of_nonneg_left hnon).trans (h.le.trans ?_)
  rw [sub_eq_add_neg, ← neg_mul]
  apply add_le_add_right
  rw [neg_mul, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [← sum_neg_distrib]
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  rw [← neg_mul, ← abs_mul, ← abs_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sum_nonneg fun _ _ => sq_nonneg _)

end Phi44.Proofs
