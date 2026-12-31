module

public import Phi44.Proofs.S8a.StepB.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fitted quartic total and the two errors (paper lines 2076–2082) -/

open Finset

namespace Phi44.Proofs.StepB

variable {N : ℕ} [NeZero N] {ρ : ℝ}

/-- The new coefficient is obtained by taking the total of the expansion. -/
public theorem fitted_total {H P Nm J E : (Fin 4 → TorusSite N) → ℝ} {L B W : ℝ}
    (hH : ∀ xs, H xs = B * P xs + J xs + W * Nm xs + E xs)
    (hJ : tensorTotal J = 0) (hfit : L * tensorTotal P = tensorTotal H) :
    (L - B) * tensorTotal P = W * tensorTotal Nm + tensorTotal E := by
  have he : tensorTotal H = B * tensorTotal P + tensorTotal J + W * tensorTotal Nm + tensorTotal E := by
    simp only [tensorTotal, hH, sum_add_distrib, ← mul_sum]
  rw [hJ, add_zero, ← hfit] at he
  rw [sub_mul, he]
  ring

/-- Subtracting the fitted profile removes the total, up to its change in stiffness. -/
public theorem projected_entry {H P P' Nm J E : (Fin 4 → TorusSite N) → ℝ} {L B W : ℝ}
    (hH : ∀ xs, H xs = B * P xs + J xs + W * Nm xs + E xs)
    (htotal : (L - B) * tensorTotal P = W * tensorTotal Nm + tensorTotal E)
    (hp : tensorTotal P ≠ 0) (xs : Fin 4 → TorusSite N) :
    H xs - L * P' xs - J xs - W * (Nm xs - tensorTotal Nm / tensorTotal P * P xs) =
      E xs - (tensorTotal E / tensorTotal P) * P xs + L * (P xs - P' xs) := by
  have h := (eq_div_iff hp).2 htotal
  rw [add_div, mul_div_assoc] at h
  rw [hH]
  linear_combination -(P xs) * h

/-- The factor in the fitted quartic coordinate stays of order the input coupling. -/
public theorem coefficient_bound {L B W p n e g : ℝ} {P Q R : ℝ}
    (hg : 0 ≤ g) (hp : 0 < p) (hPinv : 1 ≤ P * p)
    (hB : |B| ≤ 24 * g) (hW : |W| ≤ 16 * g ^ 2)
    (hn : |n| ≤ Q) (hR : 0 ≤ R) (he : |e| ≤ R * g ^ 2) (hg₁ : g ≤ 1)
    (h : (L - B) * p = W * n + e) :
    |L| ≤ (24 + P * (16 * Q + R)) * g := by
  have hP : 0 ≤ P := nonneg_of_mul_nonneg_left (zero_le_one.trans hPinv) hp
  have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg₁)]
  have hQ := (abs_nonneg _).trans hn
  have hdelta : |L - B| ≤ P * ((16 * Q + R) * g ^ 2) := by
    have hh := abs_add_le (W * n) e
    rw [← h, abs_mul, abs_of_pos hp] at hh
    have hw := mul_le_mul hW hn (abs_nonneg _) (by positivity : 0 ≤ 16 * g ^ 2)
    have hsum : |L - B| * p ≤ (16 * Q + R) * g ^ 2 := by
      rw [abs_mul] at hh
      nlinarith only [hh, hw, he]
    calc
      _ ≤ |L - B| * (P * p) := le_mul_of_one_le_right (abs_nonneg _) hPinv
      _ = P * (|L - B| * p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hP
  have hconst : 0 ≤ 16 * Q + R := by positivity
  calc
    |L| = |(L - B) + B| := by rw [sub_add_cancel]
    _ ≤ |L - B| + |B| := abs_add_le _ _
    _ ≤ P * ((16 * Q + R) * g ^ 2) + 24 * g := add_le_add hdelta hB
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hg₂ (mul_nonneg hP hconst)]

/-- Line 2014, after dividing the fitted-total equation by the profile total. -/
public theorem coupling_error {ν u g g' p n e A : ℝ} (hu : 1 / 2 ≤ u) (hu' : u ≤ 2)
    (hν : 1 / 2 ≤ ν) (hν' : ν ≤ 2) (hp : 0 < p) (hA : 1 ≤ A * p)
    (hfit : (6 * u ^ 2 * g' - 6 * ν ^ 2 * g) * p = ν ^ 4 * g ^ 2 * n + e) :
    |g' - (g - (-(ν ^ 2 / 6) * n / p) * g ^ 2)| ≤
      A * |e| + 16 * |u - ν| * |6 * u ^ 2 * g'| := by
  let L := 6 * u ^ 2 * g'
  let β := -(ν ^ 2 / 6) * n / p
  have heq : 6 * ν ^ 2 * (g' - (g - β * g ^ 2)) =
      e / p + 6 * (ν ^ 2 - u ^ 2) * g' := by
    dsimp only [β]
    field_simp [hp.ne']
    linear_combination hfit
  have hν₂ : 1 ≤ 6 * ν ^ 2 := by nlinarith only [hν, sq_nonneg (ν - 1 / 2)]
  have hdiff : |ν ^ 2 - u ^ 2| ≤ 4 * |u - ν| := by
    rw [show ν ^ 2 - u ^ 2 = (u - ν) * (-(ν + u)) by ring, abs_mul, abs_neg,
      abs_of_nonneg (show 0 ≤ ν + u by linarith only [hν, hu]), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hν', hu']) (abs_nonneg _)
  have he' : |e / p| ≤ A * |e| := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_right_comm]
    exact le_mul_of_one_le_left (abs_nonneg _) hA
  calc
    _ ≤ (6 * ν ^ 2) * |g' - (g - β * g ^ 2)| :=
      le_mul_of_one_le_left (abs_nonneg _) hν₂
    _ = |e / p + 6 * (ν ^ 2 - u ^ 2) * g'| := by
      rw [← heq, abs_mul, abs_of_nonneg (show 0 ≤ 6 * ν ^ 2 by positivity)]
    _ ≤ |e / p| + |6 * (ν ^ 2 - u ^ 2) * g'| := abs_add_le _ _
    _ ≤ A * |e| + 16 * |u - ν| * |L| := by
      apply add_le_add he'
      rw [show 6 * (ν ^ 2 - u ^ 2) * g' = (ν ^ 2 - u ^ 2) * (6 * g') by ring,
        abs_mul]
      -- A factor six is accounted for using the upper bound on the reciprocal of u².
      have hu₄ : 1 ≤ 4 * u ^ 2 := by nlinarith only [hu, sq_nonneg (u - 1 / 2)]
      have h'L : |6 * g'| ≤ 4 * |L| := by
        dsimp only [L]
        rw [show 6 * u ^ 2 * g' = u ^ 2 * (6 * g') by ring,
          abs_mul (u ^ 2), abs_of_nonneg (sq_nonneg u), ← mul_assoc]
        exact le_mul_of_one_le_left (abs_nonneg _) hu₄
      exact (mul_le_mul hdiff h'L (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Phi44.Proofs.StepB
