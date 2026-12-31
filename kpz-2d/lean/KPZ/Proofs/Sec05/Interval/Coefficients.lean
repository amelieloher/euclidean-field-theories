module

public import KPZ.Proofs.Sec05.Interval.Mild
import Mathlib.Tactic.Ring

/-!
# Multiplication of trial coefficients by the value weight

The derivative shifts in the weighted identity in Step 2 of the proof of Proposition 5.15.
-/

namespace KPZ.Interval

private theorem sum_shift (G F : ℕ → ℝ) (b c : ℕ) :
    (∑ a ∈ Finset.range (c + 1), (if b ≤ a then G (a - b) else 0) * F (c - a)) =
      ∑ a ∈ Finset.range (c + 1), G a * (if b ≤ c - a then F (c - a - b) else 0) := by
  induction c generalizing b with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    split <;> simp
  | succ c ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [Finset.sum_range_succ' (n := c + 1), Finset.sum_range_succ (n := c + 1)]
      simp only [ite_eq_right (show ¬ b + 1 ≤ 0 by omega), zero_mul,
        Nat.succ_sub_succ_eq_sub, Nat.succ_le_succ_iff, Nat.sub_self, mul_zero, add_zero]
      rw [ih b]
      apply Finset.sum_congr rfl
      intro a ha
      have ha' : a ≤ c := by have := Finset.mem_range.mp ha; omega
      rw [show c + 1 - a = (c-a) + 1 by omega]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem insertionJet_sum {A : Type*} {n : ℕ} (W : Plane → ℝ) (u : Finset A)
    (F : ℕ → A → (Fin n → Plane) → ℝ) (X : Fin (n+2) → Plane) :
    (∑ a ∈ u, insertionJet W (F 0 a) (F 1 a) (F 2 a) X) =
      insertionJet W (fun Y => ∑ a ∈ u, F 0 a Y) (fun Y => ∑ a ∈ u, F 1 a Y)
        (fun Y => ∑ a ∈ u, F 2 a Y) X := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [insertionJet]
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha, ih]
    unfold insertionJet
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    ring

private theorem insertionJet_smul {n : ℕ} (W : Plane → ℝ) (a : ℝ)
    (F : ℕ → (Fin n → Plane) → ℝ) (X : Fin (n+2) → Plane) :
    insertionJet W (fun Y => a * F 0 Y) (fun Y => a * F 1 Y) (fun Y => a * F 2 Y) X =
      a * insertionJet W (F 0) (F 1) (F 2) X := by
  unfold insertionJet
  have hm (r q : ℝ) : a * (r * q) = r * (a * q) := by ring
  rw [hm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Summing the polynomial weights in ValueAlongFlow gives coefficientwise insertion. -/
public theorem weighted_insertion {n : ℕ} (W : Plane → ℝ) (F : ℕ → (Fin n → Plane) → ℝ)
    (c : ℕ) (y : ℝ) (X : Fin (n+2) → Plane) :
    (∑ a ∈ Finset.range (c+1), insertionJet W
      (fun Z => coefficient a y * F (c-a) Z)
      (fun Z => deriv (coefficient a) y * F (c-a) Z)
      (fun Z => iteratedDeriv 2 (coefficient a) y * F (c-a) Z) X) =
        ∑ a ∈ Finset.range (c+1), coefficient a y * insertion W F (c-a) X := by
  have hl := insertionJet_sum W (Finset.range (c+1))
    (fun b a Z => iteratedDeriv b (coefficient a) y * F (c-a) Z) X
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hl
  rw [hl]
  have shift (b : ℕ) (Z : Fin n → Plane) :
      (∑ a ∈ Finset.range (c+1), iteratedDeriv b (coefficient a) y * F (c-a) Z) =
        ∑ a ∈ Finset.range (c+1), coefficient a y * (if b ≤ c-a then F (c-a-b) else 0) Z := by
    simp only [coefficient_deriv, ite_apply, Pi.zero_apply]
    exact sum_shift (fun a => coefficient a y) (fun a => F a Z) b c
  have h1 := shift 1
  simp only [iteratedDeriv_one] at h1
  simp_rw [h1, shift 2]
  let H (b a : ℕ) (Z : Fin n → Plane) := coefficient a y *
    (if b ≤ c-a then F (c-a-b) else 0) Z
  have he := insertionJet_sum W (Finset.range (c+1)) H X
  simp only [H, Nat.zero_le, ite_true, Nat.sub_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  exact insertionJet_smul W (coefficient a y)
    (fun b => if b ≤ c-a then F (c-a-b) else 0) X

end KPZ.Interval
