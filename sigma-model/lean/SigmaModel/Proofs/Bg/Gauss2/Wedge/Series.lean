module

public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel

/-! # WedgeSeries

Formalizes L3939–L3948.

-/

public section

open Finset

namespace SigmaModel.Bg

theorem WedgeSeries.proof : WedgeSeries.Stmt := by
  intro A _ δ G e P ε hG hδe hee heP J T S r
  have hT : T = -(e * G) := rfl
  have hS : S = ∑ h ∈ range (J + 1), T ^ h := rfl
  have hr : r = ∑ h ∈ range J, ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h - i) := rfl
  clear_value T S r
  have hδG : δ * G = 1 - P - ε - G * δ := by rw [← hG]; abel
  have h1 : δ * T = e - e * ε + T * δ := by
    rw [hT, mul_neg, ← mul_assoc, hδe, neg_mul, neg_neg, mul_assoc, hδG]
    simp only [mul_sub, mul_one, heP, sub_zero, neg_mul, mul_assoc]; abel
  have h2 : e * T = 0 := by rw [hT, mul_neg, ← mul_assoc, hee, zero_mul, neg_zero]
  have h3 : ∀ h, δ * T ^ (h + 1) = T ^ h * e + T ^ (h + 1) * δ
      - ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h - i) := by
    intro h
    induction h with
    | zero =>
      simp only [zero_add, pow_one, range_one, sum_singleton, pow_zero, one_mul, mul_one,
        Nat.sub_self]
      rw [h1]
      abel
    | succ h ih =>
      rw [pow_succ T (h + 1), ← mul_assoc, ih, sub_mul, add_mul,
        mul_assoc (T ^ h) e T, h2, mul_zero,
        zero_add, mul_assoc (T ^ (h + 1)) δ T, h1, sum_range_succ _ (h + 1),
        Nat.sub_self, pow_zero, mul_one,
        sum_mul]
      have : ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h - i) * T
          = ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h + 1 - i) :=
        sum_congr rfl fun i hi => by
          rw [mul_assoc, ← pow_succ, show h - i + 1 = h + 1 - i by have := mem_range.1 hi; omega]
      rw [this]; simp only [mul_add, mul_sub, mul_assoc]; abel
  have h4 : δ * S = S * (δ + e) - T ^ J * e - r := by
    have : δ * S = S * δ + ∑ h ∈ range J, T ^ h * e - r := by
      rw [hS, hr, mul_sum, sum_range_succ', sum_congr rfl fun h _ => h3 h,
        sum_sub_distrib, sum_add_distrib,
        sum_mul, sum_range_succ' (fun h => T ^ h * δ)]
      simp; abel
    rw [this, mul_add, show S * e = ∑ h ∈ range J, T ^ h * e + T ^ J * e by
      rw [hS, sum_mul, sum_range_succ]]; abel
  have h5 : S - T * S = 1 - T ^ (J + 1) := by
    rw [hS]; have := mul_neg_geom_sum T (J + 1)
    rw [← this, sub_mul, one_mul]
  have h6 : (δ + e) * (G * S) = S - T * S - P * S - ε * S - G * (δ * S) := by
    rw [add_mul, ← mul_assoc, hδG, ← mul_assoc e G S, show e * G = -T by rw [hT, neg_neg]]
    simp only [sub_mul, one_mul, neg_mul, mul_assoc]; abel
  rw [h6, h5, h4]; simp only [mul_sub, mul_assoc]; abel

end SigmaModel.Bg
