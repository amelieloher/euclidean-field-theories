module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Elementary inequalities for the lower junction

Paper `paper/phi44eps.tex`, Proposition 17.1, lines 7043–7071: the sum over the layers of the noise term (`layer_sum_le`), and the exponential decay in the distance `2^m`, which beats all powers (`far_scalar`, `pow_mul_exp_le`).
-/

public section

open Filter Topology

namespace Phi44Eps.Proofs.Lower

/-- A power times a decaying exponential is bounded. -/
theorem pow_mul_exp_le (p : ℕ) {c : ℝ} (hc : 0 < c) : ∃ S : ℝ, 0 < S ∧ ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-(c * x)) ≤ S := by
  refine ⟨(Nat.factorial p : ℝ) / c ^ p, by positivity, fun x hx => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c * x) (by positivity) p
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  linarith

/-- For `y ≥ H x L` with a large `H` the factor `e^{-cy}` beats `e^{BL} (xyL)^p` (line 7047). -/
theorem far_scalar (p : ℕ) (B : ℝ) {c : ℝ} (hc : 0 < c) : ∃ H : ℝ, 1 ≤ H ∧ ∀ x y L : ℝ, 1 ≤ x → 1 ≤ L → H * x * L ≤ y → Real.exp (B * L) * (x * y * L) ^ p * Real.exp (-(c * y)) ≤ 1 := by
  obtain ⟨S, hS, h1⟩ := pow_mul_exp_le (2 * p + 1) (show 0 < c / 2 by positivity)
  refine ⟨max (max 1 S) (2 * B / c), (le_max_left _ _).trans (le_max_left _ _), fun x y L hx hL hy => ?_⟩
  set H := max (max 1 S) (2 * B / c) with hH
  have hH1 : 1 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hHS : S ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hHB : 2 * B ≤ c * H := by
    have := le_max_right (max 1 S) (2 * B / c)
    rwa [← hH, div_le_iff₀ hc, mul_comm H] at this
  have hxL : 1 ≤ x * L := one_le_mul_of_one_le_of_one_le hx hL
  have hLx : L ≤ x * L := le_mul_of_one_le_left (by linarith) hx
  have hyH : H ≤ y := by nlinarith
  have hy1 : 1 ≤ y := hH1.trans hyH
  have hxy : x * L ≤ y := by nlinarith
  have h2 : B * L ≤ c / 2 * y := by
    have : H * L ≤ y := by nlinarith
    nlinarith
  have h3 : (x * y * L) ^ p ≤ y ^ (2 * p) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ p
    nlinarith
  have h4 := h1 y (by linarith)
  have h5 : Real.exp (B * L) * Real.exp (-(c * y)) ≤ Real.exp (-(c / 2 * y)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h6 : y * (y ^ (2 * p) * Real.exp (-(c / 2 * y))) ≤ y * 1 := by
    calc _ = y ^ (2 * p + 1) * Real.exp (-(c / 2 * y)) := by ring
      _ ≤ y * 1 := by linarith
  calc _ = (x * y * L) ^ p * (Real.exp (B * L) * Real.exp (-(c * y))) := by ring
    _ ≤ y ^ (2 * p) * Real.exp (-(c / 2 * y)) := mul_le_mul h3 h5 (by positivity) (by positivity)
    _ ≤ 1 := le_of_mul_le_mul_left h6 (by linarith)

/-- The sum over the layers (lines 7056–7060): there is no decay for `i ≤ i₁`. -/
theorem layer_sum_le : ∃ S : ℝ, 0 < S ∧ ∀ (α δ : ℝ) (i₀ i₁ : ℕ), 3 / 2 ≤ α → 0 ≤ δ → δ ≤ 1 / 32 →
    ∑ i ∈ Finset.Icc 1 i₀, Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * δ) * (1 + i) ^ 6) ≤ S * (1 + i₁) ^ 7 * Real.exp (i₁ * δ) := by
  let φ (n : ℕ) : ℝ := (1 + n) ^ 6 * Real.exp (-(1 / 16 * n))
  have hφ0 (n : ℕ) : 0 ≤ φ n := by positivity
  have hφ : Summable φ := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 6 (show (0 : ℝ) < 1 / 16 by norm_num))
    refine (h1.mul_left (Real.exp (1 / 16))).congr fun n => ?_
    push_cast
    rw [mul_left_comm, ← Real.exp_add]
    simp only [φ]
    congr 1
    · ring
    · congr 1
      ring
  have hS0 : 0 ≤ ∑' n, φ n := tsum_nonneg hφ0
  refine ⟨1 + ∑' n, φ n, by linarith, fun α δ i₀ i₁ hα hδ hδ1 => ?_⟩
  have hterm (i : ℕ) : Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * δ) * (1 + i) ^ 6) ≤ (1 + i₁) ^ 6 * Real.exp (i₁ * δ) * φ (i - i₁) := by
    have h1 : max ((i : ℝ) - i₁) 0 = ((i - i₁ : ℕ) : ℝ) := by
      rcases le_total i₁ i with h | h
      · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (Nat.cast_le.2 h))]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.2 (Nat.cast_le.2 h))]
    have h2 : (i : ℝ) ≤ i₁ + ((i - i₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ i₁ + (i - i₁))
    rw [h1]
    set n : ℝ := ((i - i₁ : ℕ) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hi1 : (0 : ℝ) ≤ i₁ := Nat.cast_nonneg _
    have h3 : (1 + (i : ℝ)) ^ 6 ≤ (1 + i₁) ^ 6 * (1 + n) ^ 6 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 6
    have h4 : Real.exp (-(α * n / 16)) * Real.exp (i * δ) ≤ Real.exp (i₁ * δ) * Real.exp (-(1 / 16 * n)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right h2 hδ, mul_le_mul_of_nonneg_right hα hn0, mul_le_mul_of_nonneg_left hδ1 hn0]
    calc _ = (Real.exp (-(α * n / 16)) * Real.exp (i * δ)) * (1 + i) ^ 6 := by ring
      _ ≤ (Real.exp (i₁ * δ) * Real.exp (-(1 / 16 * n))) * ((1 + i₁) ^ 6 * (1 + n) ^ 6) := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = _ := by
        simp only [φ, ← hn]
        ring
  have hsum : ∑ i ∈ Finset.Icc 1 i₀, φ (i - i₁) ≤ i₁ + ∑' n, φ n := by
    calc _ ≤ ∑ i ∈ Finset.range (i₁ + (i₀ + 1)), φ (i - i₁) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hφ0 _
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
      _ = ∑ i ∈ Finset.range i₁, φ (i - i₁) + ∑ n ∈ Finset.range (i₀ + 1), φ n := by
          rw [Finset.sum_range_add]
          simp only [Nat.add_sub_cancel_left]
      _ ≤ i₁ + ∑' n, φ n := by
          refine add_le_add (le_of_eq ?_) (hφ.sum_le_tsum _ fun n _ => hφ0 n)
          rw [Finset.sum_congr rfl fun i hi => by rw [Nat.sub_eq_zero_of_le (Finset.mem_range.1 hi).le]]
          simp [φ]
  have hi1 : (0 : ℝ) ≤ i₁ := Nat.cast_nonneg _
  calc _ ≤ ∑ i ∈ Finset.Icc 1 i₀, (1 + i₁) ^ 6 * Real.exp (i₁ * δ) * φ (i - i₁) := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ (1 + i₁) ^ 6 * Real.exp (i₁ * δ) * (i₁ + ∑' n, φ n) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1 + i₁) ^ 6 * Real.exp (i₁ * δ) * ((1 + ∑' n, φ n) * (1 + i₁)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.Lower
