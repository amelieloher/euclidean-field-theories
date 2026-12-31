module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Affine recurrence with geometrically bounded interval products

This is the iteration used in `GapCostAbsorb` at P2:L6306, with the product bound
from P2:L6285–6290.
-/

public section

namespace SigmaModel.GapCostAbsorb

open Finset

/-- A geometric bound for all interval products controls the sum of the propagated
forcing terms of an affine recurrence. -/
theorem affine_le_of_geometric_products {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : ℕ} {a x : ℕ → K} {B ρ X D : K}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (ha : ∀ i < t, 0 ≤ a i)
    (hprod : ∀ l ≤ t, (∏ i ∈ Ico l t, a i) ≤ B * ρ ^ (t - l))
    (hinit : x 0 ≤ X) (hrec : ∀ i < t, x (i + 1) ≤ a i * x i + D) :
    x t ≤ B * X + B * D / (1 - ρ) := by
  let c i := if i < t then a i else 0
  let d i := if i < t then D else x (i + 1)
  have hc : ∀ i ≥ 0, 0 ≤ c i := by
    intro i _
    by_cases hi : i < t
    · simpa only [c, ite_eq_left hi] using ha i hi
    · simp [c, hi]
  have hstep : ∀ i ≥ 0, x (i + 1) ≤ c i * x i + d i := by
    intro i _
    by_cases hi : i < t
    · simpa only [c, d, ite_eq_left hi] using hrec i hi
    · simp [c, d, hi]
  have hcprod (l : ℕ) : (∏ i ∈ Ico l t, c i) = ∏ i ∈ Ico l t, a i :=
    prod_congr rfl fun i hi => ite_eq_left (mem_Ico.mp hi).2
  have hB : 0 ≤ B := by
    have h := hprod t le_rfl
    simp at h
    exact zero_le_one.trans h
  have hfirst : x 0 * (∏ i ∈ Ico 0 t, c i) ≤ B * X := calc
    _ ≤ X * ∏ i ∈ Ico 0 t, c i := mul_le_mul_of_nonneg_right hinit
      (prod_nonneg fun i _ => hc i (Nat.zero_le i))
    _ ≤ X * (B * ρ ^ t) := by
      rw [hcprod]
      exact mul_le_mul_of_nonneg_left (by simpa using hprod 0 (Nat.zero_le t)) hX
    _ ≤ B * X := by
      rw [← mul_assoc, mul_comm X B]
      exact mul_le_of_le_one_right (mul_nonneg hB hX) (pow_le_one₀ hρ hρ₁.le)
  have hgeom : (∑ i ∈ range t, ρ ^ (t - 1 - i)) ≤ 1 / (1 - ρ) := by
    rw [sum_range_reflect (fun i => ρ ^ i), range_eq_Ico]
    simpa only [pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := t) hρ hρ₁
  have hforcing :
      (∑ i ∈ Ico 0 t, d i * ∏ l ∈ Ico (i + 1) t, c l) ≤ B * D / (1 - ρ) := calc
    _ ≤ ∑ i ∈ Ico 0 t, B * D * ρ ^ (t - 1 - i) := by
      apply sum_le_sum
      intro i hi
      have hit := (mem_Ico.mp hi).2
      have hexponent : t - 1 - i = t - (i + 1) := by omega
      rw [hcprod, show d i = D from ite_eq_left hit, hexponent, mul_comm B D, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hprod (i + 1) hit) hD
    _ = B * D * (∑ i ∈ range t, ρ ^ (t - 1 - i)) := by
      rw [Nat.Ico_zero_eq_range, mul_sum]
    _ ≤ B * D / (1 - ρ) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hgeom (mul_nonneg hB hD)
  exact (discrete_gronwall_prod_general hstep hc (Nat.zero_le t)).trans
    (add_le_add hfirst hforcing)

end SigmaModel.GapCostAbsorb
