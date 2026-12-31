module

public import Phi44.Proofs.S12.Average.LocalityStep
public import Phi44.Proofs.S12.Average.ScaleIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Rescaled tails of the response increments

Step 2, paper lines 4241–4250. Carry the bounds at the original scale
of each response before applying its exponential tail estimate.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem abs_factor_le_one {b κ c C : ℝ} (hb : 1 ≤ b)
    (h : 4 * (C * Real.exp (-c * (b - 1))) ^ 2 * b ^ (2 + 2 * κ) ≤ 1) :
    4 * (C * Real.exp (-c * (b - 1))) ^ 2 * (b * b ^ κ) ^ 2 ≤ 1 := by
  convert h using 2
  rw [Real.rpow_add (zero_lt_one.trans_le hb)]
  rw [Real.rpow_two, mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hb), Nat.cast_ofNat, mul_comm κ]

private theorem tail_allowance_le {b κ : ℝ} (hb : 0 < b) {δ δ' : ℝ}
    (hδ : 0 ≤ δ) (hδδ' : δ ≤ b ^ κ * δ') (j : ℕ) :
    ENNReal.ofReal ((δ / b ^ j) ^ 2) ≤
      ENNReal.ofReal ((b * b ^ κ) ^ 2) * ENNReal.ofReal ((δ' / b ^ (j + 1)) ^ 2) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg hδ (pow_nonneg hb.le _)) ?_ 2)
  calc
    _ ≤ (b ^ κ * δ') / b ^ j := div_le_div_of_nonneg_right hδδ' (pow_nonneg hb.le _)
    _ = _ := by
      rw [pow_succ]
      field_simp [hb.ne', (pow_pos hb j).ne']

/-- Exponential decay for the difference at consecutive response lengths.
The constant is uniform in the number of lengths and in the size sequence. -/
public theorem response_increment_tail {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (U : ℕ → TorusField L → TorusSite L → TorusSite L → ℂ) (δ : ℕ → ℝ)
    (m : ℕ) {b κ c C A : ℝ} (hb : 1 ≤ b) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (habs : 4 * (C * Real.exp (-c * (b - 1))) ^ 2 * b ^ (2 + 2 * κ) ≤ 1)
    (hδ : ∀ j ≤ m, 0 ≤ δ j) (hδ' : ∀ j < m, δ j ≤ b ^ κ * δ (j + 1))
    (hU : ∀ j ≤ m, ∀ x y, MemLp (fun φ => U j φ x y) 2 μ)
    (hdec : ∀ j ≤ m, ∀ d' : ℝ, 0 ≤ d' →
      farNormSq μ (U j) (b ^ j + d') ≤ ENNReal.ofReal ((C * Real.exp (-c * d' / b ^ j)) ^ 2) *
        farNormSq μ (U j) (b ^ j))
    (hsize : ∀ j ≤ m,
      farNormSq μ (scaleIncrement U 0 j) (b ^ j) ≤ ENNReal.ofReal (A * (δ j / b ^ j) ^ 2)) :
    ∀ j ≤ m, ∀ τ : ℝ, 1 ≤ τ →
      farNormSq μ (scaleIncrement U 0 j) (τ * b ^ j) ≤
        ENNReal.ofReal (8 * A * (1 + (b * b ^ κ) ^ 2) * (C * Real.exp c) ^ 2 * (δ j / b ^ j) ^ 2)
          * ENNReal.ofReal (Real.exp (-(2 * c) * τ)) := by
  let s j := farNormSq μ (U j) (b ^ j)
  let d j := ENNReal.ofReal ((δ j / b ^ j) ^ 2)
  let P := ENNReal.ofReal ((b * b ^ κ) ^ 2)
  let B := ENNReal.ofReal (2 * A)
  let a := ENNReal.ofReal ((C * Real.exp (-c * (b - 1))) ^ 2)
  have hB : B = 2 * ENNReal.ofReal A := by
    dsimp [B]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hs₀ : s 0 ≤ B * d 0 := by
    have hh := hsize 0 (Nat.zero_le m)
    change farNormSq μ (fun φ x y => U 0 φ x y - 0) _ ≤ _ at hh
    simp only [sub_zero, ENNReal.ofReal_mul hA] at hh
    rw [hB, mul_assoc]
    exact hh.trans (le_mul_of_one_le_left' (by norm_num))
  have hs (j : ℕ) (hj : j < m) : s (j + 1) ≤ B * d (j + 1) + (2 * a) * s j := by
    have hb₀ := zero_lt_one.trans_le hb
    have hpow := pow_pos hb₀ j
    have hD := hdec j hj.le (b ^ j * (b - 1)) (mul_nonneg hpow.le (sub_nonneg.mpr hb))
    rw [show b ^ j + b ^ j * (b - 1) = b ^ (j + 1) by rw [pow_succ]; ring,
      show -c * (b ^ j * (b - 1)) / b ^ j = -c * (b - 1) by field_simp [hpow.ne']] at hD
    have hsum := farNormSq_add_le
      (U := scaleIncrement U 0 (j + 1)) (V := U j)
      (fun x y => (hU (j + 1) (by omega) x y).sub (hU j hj.le x y))
      (hU j hj.le) (b ^ (j + 1))
    change farNormSq μ (fun φ x y => U (j + 1) φ x y - U j φ x y + U j φ x y) _ ≤ _ at hsum
    simp only [sub_add_cancel] at hsum
    have hsz := hsize (j + 1) (by omega)
    rw [ENNReal.ofReal_mul hA] at hsz
    calc
      _ ≤ _ := hsum
      _ ≤ 2 * (ENNReal.ofReal A * d (j + 1) + a * s j) := mul_le_mul' le_rfl (add_le_add hsz hD)
      _ = _ := by rw [hB, mul_add, mul_assoc (2 : ℝ≥0∞), mul_assoc (2 : ℝ≥0∞)]
  have hd j (hj : j < m) : d j ≤ P * d (j + 1) :=
    tail_allowance_le (zero_lt_one.trans_le hb) (hδ j hj.le) (hδ' j hj) j
  have ha : (2 * a) * 2 * P ≤ 1 := by
    have hh := ENNReal.ofReal_le_ofReal (abs_factor_le_one hb habs)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (C * Real.exp (-c * (b - 1))) ^ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, ENNReal.ofReal_one] at hh
    exact (show 2 * a * 2 * P = (4 : ℝ≥0∞) * a * P by
      rw [mul_comm (2 * a) 2, ← mul_assoc]; norm_num).le.trans hh
  have hbound := squared_tail_induction m s d B (2 * a) hs₀ hs (fun j hj => by
    calc
      _ ≤ (2 * a) * (2 * B * (P * d (j + 1))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hd j hj))
      _ = ((2 * a) * 2 * P) * (B * d (j + 1)) := by ac_rfl
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul' ha (le_rfl (a := B * d (j + 1))))
  intro j hj τ hτ
  have hfactor :
      ENNReal.ofReal ((C * Real.exp (-c * (τ - 1))) ^ 2) =
        ENNReal.ofReal ((C * Real.exp c) ^ 2) * ENNReal.ofReal (Real.exp (-(2 * c) * τ)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), show -c * (τ - 1) = c + -c * τ by ring,
      Real.exp_add, ← mul_assoc, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      show -c * τ + -c * τ = -(2 * c) * τ by ring]
  have hcombine :
      2 * (ENNReal.ofReal ((C * Real.exp (-c * (τ - 1))) ^ 2) * (2 * B * d j * (1 + P))) =
        ENNReal.ofReal (8 * A * (1 + (b * b ^ κ) ^ 2) * (C * Real.exp c) ^ 2 * (δ j / b ^ j) ^ 2)
          * ENNReal.ofReal (Real.exp (-(2 * c) * τ)) := by
    rw [hfactor, hB]
    simp only [P, d, ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * A * (1 + (b * b ^ κ) ^ 2) *
      (C * Real.exp c) ^ 2), ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * A * (1 + (b * b ^ κ) ^ 2)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * A), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    ring
  cases j with
  | zero =>
    have hh := hdec 0 (Nat.zero_le _) (τ - 1) (sub_nonneg.mpr hτ)
    rw [pow_zero, add_sub_cancel, div_one] at hh
    change farNormSq μ (fun φ x y => U 0 φ x y - 0) _ ≤ _
    rw [← hcombine]
    simp only [sub_zero, pow_zero, mul_one]
    exact hh.trans (by
      have hB₀ : s 0 ≤ 2 * B * d 0 * (1 + P) :=
        (hbound 0 hj).trans (le_mul_of_one_le_right' le_self_add)
      have hh := mul_le_mul' (le_rfl (a := ENNReal.ofReal ((C * Real.exp (-c * (τ - 1))) ^ 2))) hB₀
      exact hh.trans (le_mul_of_one_le_left' (by norm_num)))
  | succ j =>
    rw [← hcombine]
    have hjm : j < m := hj
    have hh := adjacent_increment_tail (hU _ hj) (hU j hjm.le)
      (pow_pos (zero_lt_one.trans_le hb) j) (pow_le_pow_right₀ hb (Nat.le_succ j)) hc.le hC hτ
      (hdec _ hj) (hdec j hjm.le)
    refine hh.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    calc
      _ ≤ 2 * B * d (j + 1) + 2 * B * (P * d j.succ) :=
        add_le_add (hbound _ hj) ((hbound j hjm.le).trans (mul_le_mul' le_rfl (hd j hjm)))
      _ = _ := by rw [mul_add, mul_one]; ac_rfl

end Phi44.Proofs.Average
