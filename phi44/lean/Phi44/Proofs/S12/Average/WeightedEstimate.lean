module

public import Phi44.Proofs.S12.Average.Recurrence
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Closing the weighted recursion below the response scale

Step 6, paper lines 4284–4288. Set (q=b^{-1/4}), so the ratio of
the current scale to the response scale is (q^{4(j-n)}).
-/

namespace Phi44.Proofs.Average

private theorem geometric_shell_bound (q : ℝ) (hq : 0 ≤ q) (hq₁ : q < 1) (j : ℕ) :
    (∑ k ∈ Finset.range j, q ^ (j - k)) ≤ (1 - q)⁻¹ := by
  have hh := Finset.sum_range_reflect (fun k => q ^ k) (j + 1)
  simp only [Nat.add_sub_cancel] at hh
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), q ^ (j - k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j)) fun _ _ _ => pow_nonneg hq _
    _ = ∑ k ∈ Finset.range (j + 1), q ^ k := hh
    _ = (1 - q ^ (j + 1)) / (1 - q) := by
      rw [geom_sum_eq hq₁.ne, ← neg_div_neg_eq]
      congr 1 <;> ring
    _ ≤ _ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq _)) (sub_nonneg.mpr hq₁.le)

/-- The weighted row bound, from the bounds on the initial row, the
propagated errors, and the linearized commutator. The constant is uniform
in the response level (j) and in its size (delta). -/
public theorem weighted_estimate (W E : ℕ → ℝ) (A B q δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : 0 < q) (hq₁ : q < 1) (hδ : 0 < δ) (j : ℕ) (hW₀ : ∀ k ≤ j, 0 ≤ W k)
    (hE : ∀ k < j, E k ≤ B * (q ^ (3 * (j - k)) * W k + q ^ (7 * (j - k)) * δ))
    (hW : ∀ n ≤ j, W n ≤ A * (δ * q ^ (4 * (j - n))) +
      ∑ k ∈ Finset.range n, E k / q ^ (4 * (n - (k + 1)))) :
    ∀ n ≤ j, W n ≤ ((1 + A) * Real.exp (B * (1 - q ^ 3)⁻¹)) * (δ * q ^ (4 * (j - n))) := by
  let s n := δ * q ^ (4 * (j - n))
  let θ n := W n / s n
  let a k := B * (q ^ 3) ^ (j - k)
  have hs n : 0 < s n := mul_pos hδ (pow_pos hq _)
  have ha k : 0 ≤ a k := mul_nonneg hB (pow_nonneg (pow_nonneg hq.le _) _)
  have hq₃ : q ^ (3 : ℕ) < 1 := pow_lt_one₀ hq.le hq₁ (by decide)
  have hS : ∑ k ∈ Finset.range j, a k ≤ B * (1 - q ^ 3)⁻¹ := by
    change (∑ k ∈ Finset.range j, B * (q ^ 3) ^ (j - k)) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric_shell_bound _ (pow_nonneg hq.le _) hq₃ j) hB
  have hforce (k n : ℕ) (hk : k < n) (hn : n ≤ j) :
      E k / q ^ (4 * (n - (k + 1))) / s n ≤ a k * (1 + θ k) := by
    have hEn : E k ≤ B * (q ^ (3 * (j - k)) * W k + q ^ (7 * (j - k)) * δ) :=
      hE k (hk.trans_le hn)
    have hpow : q ^ (4 * (n - (k + 1))) * s n = s k / q ^ 4 := by
      apply (eq_div_iff (pow_pos hq 4).ne').mpr
      unfold s
      rw [mul_left_comm, mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    have hx : q ^ (7 * (j - k)) * δ = q ^ (3 * (j - k)) * s k := by
      unfold s
      rw [mul_left_comm, mul_comm _ δ, ← pow_add]
      congr 2
      omega
    have ha' : a k = B * q ^ (3 * (j - k)) := by unfold a; rw [← pow_mul]
    have hE' : E k ≤ a k * (1 + θ k) * s k := by
      rw [hx] at hEn
      refine hEn.trans_eq ?_
      rw [ha']
      change _ = B * q ^ (3 * (j - k)) * (1 + W k / s k) * s k
      field_simp [(hs k).ne']
      ring
    rw [div_div, hpow]
    have hpos : 0 < s k / q ^ 4 := div_pos (hs k) (pow_pos hq _)
    apply (div_le_iff₀ hpos).mpr
    have hθ₀ : 0 ≤ θ k := div_nonneg (hW₀ k (hk.le.trans hn)) (hs k).le
    have hEnn : 0 ≤ a k * (1 + θ k) := mul_nonneg (ha k) (add_nonneg zero_le_one hθ₀)
    calc
      _ ≤ a k * (1 + θ k) * s k := hE'
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by apply (le_div_iff₀ (pow_pos hq 4)).mpr
            exact mul_le_of_le_one_right (hs k).le (pow_le_one₀ hq.le hq₁.le)) hEnn
  have hθ (n : ℕ) (hn : n ≤ j) : θ n ≤ A + ∑ k ∈ Finset.range n, a k * (1 + θ k) := by
    have hh := div_le_div_of_nonneg_right (hW n hn) (hs n).le
    change θ n ≤ (A * s n + ∑ k ∈ Finset.range n, E k / q ^ (4 * (n - (k + 1)))) / s n at hh
    rw [add_div, mul_div_cancel_right₀ _ (hs n).ne', div_eq_mul_inv, Finset.sum_mul] at hh
    exact hh.trans (add_le_add_right (Finset.sum_le_sum fun k hk =>
      hforce k n (Finset.mem_range.mp hk) hn) _)
  intro n hn
  have hh := weighted_gronwall θ a A _ hA ha j hθ hS n hn
  apply (div_le_iff₀ (hs n)).mp
  exact (le_add_of_nonneg_left zero_le_one).trans hh

end Phi44.Proofs.Average
