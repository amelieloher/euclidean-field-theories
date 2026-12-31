module

public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing

/-! # WedgeSeriesOnSource

Formalizes L3939–L3948.

-/

public section

open Finset

namespace SigmaModel.Bg

theorem WedgeSeriesOnSource.proof : WedgeSeriesOnSource.Stmt := by
  intro M _ δ G e P ε J f hδe hee heP T S r hG
  have hT : T = -(e * G) := rfl
  have hS : S = ∑ h ∈ range (J + 1), T ^ h := rfl
  have hr : r = ∑ h ∈ range J, ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h - i) := rfl
  clear_value T S r
  let ev : AddMonoid.End M →+ M := ⟨⟨fun X => X f, rfl⟩, fun _ _ => rfl⟩
  have cong : ∀ X Y Z : AddMonoid.End M, ev X = ev Y → ev (Z * X) = ev (Z * Y) :=
    fun X Y Z h => congrArg Z h
  have hδG : ∀ h ≤ J, ev (δ * G * T ^ h) = ev ((1 - P - ε - G * δ) * T ^ h) := fun h hh => by
    have h0 : ev ((δ * G + G * δ) * T ^ h) = ev ((1 - P - ε) * T ^ h) := hG h hh
    rw [sub_mul _ (G * δ), map_sub, ← h0, ← map_sub]; congr 1; noncomm_ring
  have h2 : e * T = 0 := by rw [hT, mul_neg, ← mul_assoc, hee, zero_mul, neg_zero]
  have h1 : ∀ h ≤ J, ev (δ * T * T ^ h) = ev ((e - e * ε + T * δ) * T ^ h) := fun h hh => by
    have e1 : δ * T * T ^ h = e * (δ * G * T ^ h) := by
      rw [hT, mul_neg, ← mul_assoc, hδe]; noncomm_ring
    have e2 : (e - e * ε + T * δ) * T ^ h = e * ((1 - P - ε - G * δ) * T ^ h) := by
      have : e - e * ε + T * δ = e * (1 - P - ε - G * δ) := by
        rw [hT]; simp only [mul_sub, mul_one, heP, sub_zero, neg_mul, mul_assoc]; abel
      rw [this, mul_assoc]
    rw [e1, e2]
    exact cong _ _ e (hδG h hh)
  have h3 : ∀ h < J, ev (δ * T ^ (h + 1)) = ev (T ^ h * e + T ^ (h + 1) * δ
      - ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h - i)) := by
    intro h
    induction h with
    | zero =>
      intro hh
      have := h1 0 (Nat.zero_le _)
      simp only [pow_zero, mul_one] at this
      simp only [zero_add, pow_one, range_one, sum_singleton, pow_zero, one_mul, mul_one,
        Nat.sub_self]
      rw [this]; congr 1; abel
    | succ h ih =>
      intro hh
      have ih := ih (by omega)
      have a1 : δ * T ^ (h + 1 + 1) = δ * T * T ^ (h + 1) := by
        rw [pow_succ' T (h + 1), mul_assoc]
      rw [a1, h1 (h + 1) hh.le]
      have a2 : (e - e * ε + T * δ) * T ^ (h + 1) =
          T * (δ * T ^ (h + 1)) - e * ε * T ^ (h + 1) := by
        have : e * T ^ (h + 1) = 0 := by rw [pow_succ', ← mul_assoc, h2, zero_mul]
        rw [add_mul, sub_mul, this]; simp only [mul_assoc]; abel
      rw [a2, map_sub, cong _ _ T ih, ← map_sub]
      congr 1
      rw [sum_range_succ' _ (h + 1)]
      simp only [mul_sub, mul_add, mul_sum, pow_zero, one_mul, Nat.sub_zero,
        ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
      abel
  have h4 : ev (δ * S) = ev (S * (δ + e) - T ^ J * e - r) := by
    have : ev (δ * S) = ev (S * δ + ∑ h ∈ range J, T ^ h * e - r) := by
      have b : ev (∑ h ∈ range J, δ * T ^ (h + 1)) =
          ev (∑ h ∈ range J, (T ^ h * e + T ^ (h + 1) * δ
          - ∑ i ∈ range (h + 1), T ^ i * (e * ε) * T ^ (h - i))) := by
        rw [map_sum, map_sum]
        exact sum_congr rfl fun h hh => h3 h (mem_range.1 hh)
      rw [hS, mul_sum, sum_range_succ', map_add, b, ← map_add]
      congr 1
      rw [hr, sum_sub_distrib, sum_add_distrib, sum_mul, sum_range_succ' (fun h => T ^ h * δ)]
      simp; abel
    rw [this]; congr 1
    rw [mul_add, show S * e = ∑ h ∈ range J, T ^ h * e + T ^ J * e by
      rw [hS, sum_mul, sum_range_succ]]; abel
  have h5 : S - T * S = 1 - T ^ (J + 1) := by
    rw [hS]; have := mul_neg_geom_sum T (J + 1)
    rw [← this, sub_mul, one_mul]
  have h6 : ev (δ * G * S) = ev ((1 - P - ε - G * δ) * S) := by
    rw [hS, mul_sum, mul_sum, map_sum, map_sum]
    exact sum_congr rfl fun h hh => hδG h (by have := mem_range.1 hh; omega)
  change ev 1 - ev ((δ + e) * (G * S)) =
    ev (T ^ (J + 1) + P * S + G * S * (δ + e) - G * T ^ J * e + (ε * S - G * r))
  have c1 : (δ + e) * (G * S) = δ * G * S - T * S := by rw [hT]; noncomm_ring
  rw [c1, map_sub, h6, ← map_sub,
    show (1 - P - ε - G * δ) * S - T * S = (1 - T ^ (J + 1)) - P * S - ε * S - G * (δ * S) by
      rw [← h5]; noncomm_ring,
    map_sub _ _ (G * (δ * S)), cong _ _ G h4, ← map_sub, ← map_sub]
  congr 1
  simp only [mul_sub, mul_assoc]; abel

end SigmaModel.Bg
