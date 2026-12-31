module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ENNReal.BigOperators

/-!
# l.localcoeff: elementary estimates for the rates

`(1+i)^M e^{-ri} ≤ Ke^{-ri/2}` (`polyexp`), `Σ_{k<i} e^{-rk} ≤ (1-e^{-r})⁻¹` (`geom_exp`), and
`Σ_{k<i} e^{-a(i-1-k)}e^{-bk} ≤ Ke^{-ρi}` (`conv_exp`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open Finset
open scoped ENNReal

theorem polyexp (M : ℕ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ,
    (1 + (i : ℝ)) ^ M * Real.exp (-(r * i)) ≤ K * Real.exp (-(r / 2 * i)) := by
  refine ⟨M.factorial * (2 / r) ^ M * Real.exp (r / 2), by positivity, fun i => ?_⟩
  have hx : 0 ≤ r * (1 + (i : ℝ)) / 2 := by positivity
  have h1 := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp _ hx M)
  have h2 : (1 + (i : ℝ)) ^ M = (2 / r) ^ M * (r * (1 + (i : ℝ)) / 2) ^ M := by
    rw [← mul_pow]; congr 1; field_simp
  have h3 : Real.exp (r * (1 + (i : ℝ)) / 2) = Real.exp (r / 2) * Real.exp (r / 2 * i) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (r / 2 * i) * Real.exp (-(r * i)) = Real.exp (-(r / 2 * i)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + (i : ℝ)) ^ M * Real.exp (-(r * i))
      = (2 / r) ^ M * (r * (1 + (i : ℝ)) / 2) ^ M * Real.exp (-(r * i)) := by rw [h2]
    _ ≤ (2 / r) ^ M * (Real.exp (r * (1 + (i : ℝ)) / 2) * M.factorial) * Real.exp (-(r * i)) := by
        gcongr
    _ = M.factorial * (2 / r) ^ M * Real.exp (r / 2) * Real.exp (-(r / 2 * i)) := by
        rw [h3, ← h4]; ring

theorem exp_nat (r : ℝ) (k : ℕ) : Real.exp (-(r * k)) = Real.exp (-r) ^ k := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem geom_exp {r : ℝ} (hr : 0 < r) (i : ℕ) :
    ∑ k ∈ range i, Real.exp (-(r * k)) ≤ (1 - Real.exp (-r))⁻¹ := by
  have hq0 : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
  have hq1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [exp_nat]
  exact ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun k _ => pow_nonneg hq0 k).trans_eq
    (tsum_geometric_of_lt_one hq0 hq1)

theorem conv_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ K ρ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ∀ i : ℕ,
    ∑ k ∈ range i, Real.exp (-(a * ((i - 1 - k : ℕ) : ℝ))) * Real.exp (-(b * k)) ≤
      K * Real.exp (-(ρ * i)) := by
  set ρ₀ := min a b
  have hρ₀ : 0 < ρ₀ := lt_min ha hb
  obtain ⟨K₁, hK₁, hp⟩ := polyexp 1 hρ₀
  refine ⟨Real.exp ρ₀ * K₁, ρ₀ / 2, by positivity, half_pos hρ₀, fun i => ?_⟩
  have hterm : ∀ k ∈ range i, Real.exp (-(a * ((i - 1 - k : ℕ) : ℝ))) * Real.exp (-(b * k)) ≤
      Real.exp ρ₀ * Real.exp (-(ρ₀ * i)) := by
    intro k hk
    rw [mem_range] at hk
    have hc : ((i - 1 - k : ℕ) : ℝ) + k + 1 = i := by
      have : i - 1 - k + k + 1 = i := by omega
      exact_mod_cast this
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : ρ₀ * ((i - 1 - k : ℕ) : ℝ) ≤ a * ((i - 1 - k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have h2 : ρ₀ * (k : ℝ) ≤ b * k := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    nlinarith
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [card_range, nsmul_eq_mul]
  have h3 := hp i
  rw [pow_one] at h3
  have h4 : (i : ℝ) * (Real.exp ρ₀ * Real.exp (-(ρ₀ * i))) ≤
      Real.exp ρ₀ * ((1 + (i : ℝ)) * Real.exp (-(ρ₀ * i))) := by
    have := (Real.exp_pos ρ₀).le
    have := (Real.exp_pos (-(ρ₀ * i))).le
    nlinarith
  refine h4.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

theorem sum_ofReal_le {ι : Type} (s : Finset ι) {x : ι → ℝ≥0∞} {f : ι → ℝ} (hf : ∀ k ∈ s, 0 ≤ f k)
    (h : ∀ k ∈ s, x k ≤ ENNReal.ofReal (f k)) : ∑ k ∈ s, x k ≤ ENNReal.ofReal (∑ k ∈ s, f k) := by
  rw [ENNReal.ofReal_sum_of_nonneg hf]
  exact sum_le_sum h

theorem geom_const_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ (1 - Real.exp (-r))⁻¹ :=
  inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))

theorem sum_geom_le {C K r : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hr : 0 < r) (i : ℕ) :
    ∑ k ∈ range i, C * (K * Real.exp (-(r * k))) ≤ C * K * (1 - Real.exp (-r))⁻¹ := by
  rw [← mul_sum, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geom_exp hr i) hK) hC

end YMFlow.M2.Proofs.LocalCoeff
