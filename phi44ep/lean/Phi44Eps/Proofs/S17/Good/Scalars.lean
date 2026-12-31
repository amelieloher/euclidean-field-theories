module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scalar estimates for the error terms at a good rate

Paper `paper/phi44eps.tex`, proof of Lemma 17.4, lines 7117–7131: the sum over the layers (`layer_sum_le`, `sum_factor_le`) and the interpolation between the two members of the minimum in the last layer
(`last_factor_le`).
-/

public section

namespace Phi44Eps.Proofs.GoodRate

/-- The sum over the layers: the layers `i ≤ i₁` do not decay, and for `i > i₁` the decay beats the powers. -/
theorem layer_sum_le : ∃ S : ℝ, 0 < S ∧ ∀ (α δ L : ℝ) (i₀ i₁ : ℕ), 3 / 2 ≤ α → 0 ≤ δ → δ ≤ 1 / 32 → 1 ≤ L →
    ∑ i ∈ Finset.Icc 1 i₀, Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * δ) * (L + i) ^ 6) ≤ S * ((L + i₁) ^ 7 * Real.exp (i₁ * δ)) := by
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
  refine ⟨1 + ∑' n, φ n, by linarith, fun α δ L i₀ i₁ hα hδ hδ1 hL => ?_⟩
  have hi1 : (0 : ℝ) ≤ i₁ := Nat.cast_nonneg _
  have hterm (i : ℕ) : Real.exp (-(α * max ((i : ℝ) - i₁) 0 / 16)) * (Real.exp (i * δ) * (L + i) ^ 6) ≤ (L + i₁) ^ 6 * Real.exp (i₁ * δ) * φ (i - i₁) := by
    have h1 : max ((i : ℝ) - i₁) 0 = ((i - i₁ : ℕ) : ℝ) := by
      rcases le_total i₁ i with h | h
      · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (Nat.cast_le.2 h))]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.2 (Nat.cast_le.2 h))]
    have h2 : (i : ℝ) ≤ i₁ + ((i - i₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ i₁ + (i - i₁))
    rw [h1]
    set n : ℝ := ((i - i₁ : ℕ) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h3 : (L + (i : ℝ)) ^ 6 ≤ (L + i₁) ^ 6 * (1 + n) ^ 6 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 6
    have h4 : Real.exp (-(α * n / 16)) * Real.exp (i * δ) ≤ Real.exp (i₁ * δ) * Real.exp (-(1 / 16 * n)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right h2 hδ, mul_le_mul_of_nonneg_right hα hn0, mul_le_mul_of_nonneg_left hδ1 hn0]
    calc _ = (Real.exp (-(α * n / 16)) * Real.exp (i * δ)) * (L + i) ^ 6 := by ring
      _ ≤ (Real.exp (i₁ * δ) * Real.exp (-(1 / 16 * n))) * ((L + i₁) ^ 6 * (1 + n) ^ 6) := mul_le_mul h4 h3 (by positivity) (by positivity)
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
  calc _ ≤ ∑ i ∈ Finset.Icc 1 i₀, (L + i₁) ^ 6 * Real.exp (i₁ * δ) * φ (i - i₁) := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ (L + i₁) ^ 6 * Real.exp (i₁ * δ) * (i₁ + ∑' n, φ n) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (L + i₁) ^ 6 * Real.exp (i₁ * δ) * ((1 + ∑' n, φ n) * (L + i₁)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

/-- The loss of the layers `i ≤ i₁` (line 7122), where `i₁ ≤ C(Λ + log t)`. -/
theorem sum_factor_le {C Λ α δ L t i₁ : ℝ} (hC : 0 < C) (hα : 3 / 2 ≤ α) (hδ : 0 ≤ δ) (hCδ : 32 * C * δ ≤ 1) (hCΛ : C * (δ * Λ) ≤ 1) (hL : 1 ≤ L) (hΛL : Λ ≤ L) (ht : 1 ≤ t) (htL : Real.log t ≤ L)
    (hi0 : 0 ≤ i₁) (hi : i₁ ≤ C * (Λ + Real.log t)) : t ^ (-(α / 8)) * ((L + i₁) ^ 7 * Real.exp (i₁ * δ)) ≤ (1 + 2 * C) ^ 7 * Real.exp 1 * (L ^ 7 * t ^ (-(α / 10))) := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_nonneg ht
  have h1 : L + i₁ ≤ (1 + 2 * C) * L := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hΛL htL) hC.le]
  have h2 : Real.exp (i₁ * δ) ≤ Real.exp 1 * t ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hi hδ, mul_le_mul_of_nonneg_right hCδ hl]
  have h3 : t ^ (-(α / 8)) * t ^ (1 / 32 : ℝ) ≤ t ^ (-(α / 10)) := by
    rw [← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have p0 : 0 ≤ t ^ (-(α / 8)) := Real.rpow_nonneg ht0.le _
  calc _ ≤ t ^ (-(α / 8)) * (((1 + 2 * C) * L) ^ 7 * (Real.exp 1 * t ^ (1 / 32 : ℝ))) := by gcongr
    _ = (1 + 2 * C) ^ 7 * Real.exp 1 * L ^ 7 * (t ^ (-(α / 8)) * t ^ (1 / 32 : ℝ)) := by ring
    _ ≤ (1 + 2 * C) ^ 7 * Real.exp 1 * L ^ 7 * t ^ (-(α / 10)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The last layer (lines 7125–7131): interpolation between the two members of the minimum. Here `x = ℓ/(4s₀) ≥ e^{2Λ}`, `r = ρ_{i₀}/ℓ ≤ e/x`, and `a ≤ D x^p` with a small exponent `p`. -/
theorem last_factor_le {C Λ α t x r a D p : ℝ} (hC : 0 < C) (hα : 3 / 2 ≤ α) (hΛ : 1 ≤ Λ) (ht : 1 ≤ t) (hx : Real.exp (2 * Λ) ≤ x) (hr0 : 0 ≤ r) (hr : r ≤ Real.exp 1 / x) (hD : 0 ≤ D)
    (ha : a ≤ D * x ^ p) (hp : 8 * (C + 2) * p ≤ 1) :
    a * min (t ^ (-α)) (Real.exp (Λ / 2) * t ^ C * r ^ (α / 4)) ≤ Real.exp 1 * D * t ^ (-(α / 5)) := by
  have ht0 : 0 < t := by linarith
  have hx1 : 1 ≤ x := (Real.one_le_exp (by linarith)).trans hx
  have hx0 : 0 < x := by linarith
  have hex : Real.exp 1 ≤ x := (Real.exp_le_exp.2 (by linarith)).trans hx
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set θ := (C + 2)⁻¹ with hθ
  have hC2 : 0 < C + 2 := by linarith
  have hθ0 : 0 < θ := inv_pos.2 hC2
  have hθC : θ * (C + 2) = 1 := inv_mul_cancel₀ hC2.ne'
  have hθ1 : θ ≤ 1 := by nlinarith
  -- the second member
  have h1 : Real.exp (Λ / 2) ≤ x ^ (1 / 4 : ℝ) := by
    calc Real.exp (Λ / 2) = Real.exp (2 * Λ) ^ (1 / 4 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hx (by norm_num)
  have h2 : r ^ (α / 4) ≤ Real.exp 1 * x ^ (-(3 / 8) : ℝ) := by
    have hb0 : 0 < Real.exp 1 / x := by positivity
    calc r ^ (α / 4) ≤ (Real.exp 1 / x) ^ (α / 4) := Real.rpow_le_rpow hr0 hr (by linarith)
      _ ≤ (Real.exp 1 / x) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb0 ((div_le_one hx0).2 hex) (by linarith)
      _ = Real.exp 1 ^ (3 / 8 : ℝ) * x ^ (-(3 / 8) : ℝ) := by rw [Real.div_rpow (Real.exp_pos _).le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
        exact (Real.rpow_le_rpow_of_exponent_le he1 (by norm_num)).trans_eq (Real.rpow_one _)
  have h3 : Real.exp (Λ / 2) * t ^ C * r ^ (α / 4) ≤ Real.exp 1 * (t ^ C * x ^ (-(1 / 8) : ℝ)) := by
    calc _ ≤ x ^ (1 / 4 : ℝ) * t ^ C * (Real.exp 1 * x ^ (-(3 / 8) : ℝ)) := by gcongr
      _ = Real.exp 1 * (t ^ C * (x ^ (1 / 4 : ℝ) * x ^ (-(3 / 8) : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  -- the interpolation
  set m := min (t ^ (-α)) (Real.exp (Λ / 2) * t ^ C * r ^ (α / 4)) with hm
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hB : 0 < Real.exp 1 * (t ^ C * x ^ (-(1 / 8) : ℝ)) := by positivity
  have h4 : m ≤ (t ^ (-α)) ^ (1 - θ) * (Real.exp 1 * (t ^ C * x ^ (-(1 / 8) : ℝ))) ^ θ := by
    calc m = m ^ (1 - θ) * m ^ θ := by
          rw [← Real.rpow_add_of_nonneg hm0 (by linarith) hθ0.le, sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm0 (min_le_left _ _) (by linarith)) (Real.rpow_le_rpow hm0 ((min_le_right _ _).trans h3) hθ0.le) (by positivity) (by positivity)
  have h5 : (t ^ (-α)) ^ (1 - θ) * (Real.exp 1 * (t ^ C * x ^ (-(1 / 8) : ℝ))) ^ θ ≤ Real.exp 1 * t ^ (-(α / 5)) * x ^ (-(θ / 8)) := by
    have e1 : (Real.exp 1 * (t ^ C * x ^ (-(1 / 8) : ℝ))) ^ θ = Real.exp 1 ^ θ * (t ^ (C * θ) * x ^ (-(θ / 8))) := by
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht0.le, ← Real.rpow_mul hx0.le]
      congr 3
      ring
    rw [e1, ← Real.rpow_mul ht0.le]
    calc _ = Real.exp 1 ^ θ * (t ^ (-α * (1 - θ)) * t ^ (C * θ)) * x ^ (-(θ / 8)) := by ring
      _ ≤ Real.exp 1 * t ^ (-(α / 5)) * x ^ (-(θ / 8)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
        · exact (Real.rpow_le_rpow_of_exponent_le he1 hθ1).trans_eq (Real.rpow_one _)
        · rw [← Real.rpow_add ht0]
          refine Real.rpow_le_rpow_of_exponent_le ht ?_
          nlinarith
  have hpθ : p ≤ θ / 8 := by
    rw [hθ, ← one_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  calc a * m ≤ D * x ^ p * (Real.exp 1 * t ^ (-(α / 5)) * x ^ (-(θ / 8))) := mul_le_mul ha (h4.trans h5) hm0 (by positivity)
    _ = Real.exp 1 * D * t ^ (-(α / 5)) * (x ^ p * x ^ (-(θ / 8))) := by ring
    _ ≤ Real.exp 1 * D * t ^ (-(α / 5)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    _ = _ := mul_one _

end Phi44Eps.Proofs.GoodRate
