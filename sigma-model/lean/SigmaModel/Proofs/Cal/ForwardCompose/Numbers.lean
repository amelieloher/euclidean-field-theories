module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radii and the sum of the errors

For `CalForwardCompose` (P2:L4643,L4648). The radius at depth `k` grows like `(1+k)²`, which covers
a logarithmic power of the strength and makes the sum of the errors times the size of the region
decay exponentially.
-/

public section

namespace SigmaModel.CalForwardCompose

open Real

/-- A power of the logarithm is at most linear. -/
theorem one_add_log_pow_le (P : ℕ) {b x : ℝ} (hb : 1 ≤ b) (hbx : b ≤ x) :
    (1 + log b) ^ P ≤ (P + 1 : ℝ) ^ P * x := by
  have hx : 1 ≤ x := hb.trans hbx
  rcases eq_or_ne P 0 with rfl | hP
  · simpa using hx
  set y := x ^ ((P : ℝ)⁻¹) with hy
  have hy1 : 1 ≤ y := one_le_rpow hx (by positivity)
  have hyP : y ^ P = x := rpow_inv_natCast_pow (by linarith) hP
  have hlx : log x = P * log y := by rw [← hyP, log_pow]
  have h1 : log b ≤ log x := log_le_log (by linarith) hbx
  have h2 : log y ≤ y - 1 := log_le_sub_one_of_pos (by linarith)
  have h3 : (P : ℝ) * log y ≤ P * (y - 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 + log b ≤ (P + 1) * y := by nlinarith
  have h5 : 0 ≤ 1 + log b := by linarith [log_nonneg hb]
  calc (1 + log b) ^ P ≤ ((P + 1) * y) ^ P := pow_le_pow_left₀ h5 h4 P
    _ = (P + 1 : ℝ) ^ P * x := by rw [mul_pow, hyP]

/-- The least radius of a stage is covered by the radius at its depth. -/
theorem radius_le (P M T k : ℕ) {C₁ CL H d b : ℝ} (hC₁ : 0 ≤ C₁) (hH : 1 ≤ H)
    (hb : 1 ≤ b) (hbd : b ≤ CL * (H + d)) (hd0 : 0 ≤ d) (hd : d ≤ k + 1)
    (hM : C₁ * ((P + 1 : ℝ) ^ P * (max 1 CL * (H + 1))) ≤ M) (hT : M ≤ T) :
    ⌈C₁ * (1 + log b) ^ P⌉₊ ≤ T * (1 + k) ^ 2 := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hbx : b ≤ max 1 CL * (H + 1) * (k + 1) := by
    have h1 : CL * (H + d) ≤ max 1 CL * (H + d) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    have h2 : H + d ≤ (H + 1) * (k + 1) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left 1 CL))
    rw [mul_assoc]
    exact hbd.trans (h1.trans h3)
  rw [Nat.ceil_le]
  have h1 := mul_le_mul_of_nonneg_left (one_add_log_pow_le P hb hbx) hC₁
  have h2 : (M : ℝ) * (k + 1) ≤ (T : ℝ) * (1 + k) ^ 2 := by
    have h3 : (k : ℝ) + 1 ≤ (1 + k) ^ 2 := by nlinarith
    exact mul_le_mul (by exact_mod_cast hT) h3 (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hM (show (0 : ℝ) ≤ k + 1 by positivity)
  have e : C₁ * ((P + 1 : ℝ) ^ P * (max 1 CL * (H + 1) * (k + 1)))
      = C₁ * ((P + 1 : ℝ) ^ P * (max 1 CL * (H + 1))) * (k + 1) := by ring
  push_cast
  linarith

theorem sq_one_add_le_four_pow (k : ℕ) : (1 + k) ^ 2 ≤ 4 ^ k := by
  have h : 1 + k ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  calc (1 + k) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- One term of the sum of the errors. -/
theorem term_le {t m β L : ℝ} (ht : 1 ≤ t) (hm : t ≤ m) (hL : 1 ≤ L)
    (hβ : 2 * log L + 3 ≤ β) (k : ℕ) :
    t ^ 2 * L ^ (2 * k) * exp (-(β * (m * (1 + k) ^ 2))) ≤ exp (-t) * (1 / 2) ^ k := by
  have hlog : 0 ≤ log L := log_nonneg hL
  have hβ0 : 0 ≤ β := by linarith
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : t + k ≤ m * (1 + k) ^ 2 := by
    have h2 : t * (1 + 2 * k) ≤ m * (1 + k) ^ 2 :=
      mul_le_mul hm (by nlinarith) (by positivity) (by linarith)
    nlinarith
  have h3 : exp (-(β * (m * (1 + k) ^ 2))) ≤ exp (-(β * t)) * exp (-(β * k)) := by
    rw [← exp_add, exp_le_exp]
    nlinarith
  have h4 : t ^ 2 * exp (-(β * t)) ≤ exp (-t) := by
    have h5 : t ≤ exp t := by linarith [add_one_le_exp t]
    have h6 : t ^ 2 ≤ exp (2 * t) := by
      rw [two_mul, exp_add, sq]
      exact mul_le_mul h5 h5 (by linarith) (exp_nonneg _)
    refine (mul_le_mul_of_nonneg_right h6 (exp_nonneg _)).trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith
  have h7 : L ^ (2 * k) * exp (-(β * k)) ≤ (1 / 2) ^ k := by
    have e : L ^ (2 * k) * exp (-(β * k)) = exp (2 * log L - β) ^ k := by
      conv_lhs => rw [← exp_log (show 0 < L by linarith)]
      rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul, exp_eq_exp]
      push_cast
      ring
    rw [e]
    refine pow_le_pow_left₀ (exp_nonneg _) ?_ k
    have h8 : exp (2 * log L - β) ≤ exp (-3) := exp_le_exp.mpr (by linarith)
    refine h8.trans ?_
    rw [exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [add_one_le_exp (3 : ℝ)])
  calc t ^ 2 * L ^ (2 * k) * exp (-(β * (m * (1 + k) ^ 2)))
      ≤ t ^ 2 * L ^ (2 * k) * (exp (-(β * t)) * exp (-(β * k))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (t ^ 2 * exp (-(β * t))) * (L ^ (2 * k) * exp (-(β * k))) := by ring
    _ ≤ exp (-t) * (1 / 2) ^ k :=
        mul_le_mul h4 h7 (by positivity) (exp_nonneg _)

theorem sum_half_depth_le (J : ℕ) : ∑ i : Fin (J + 1), (1 / 2 : ℝ) ^ (J - i.val) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (J - i))]
  have h := Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ i) (J + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  exact sum_geometric_two_le _

/-- The sum of the errors at all levels and at the terminal draws. -/
theorem total_le (J : ℕ) {C₁ t m β L E a : ℝ} (hC₁ : 0 ≤ C₁) (ht : 1 ≤ t) (hm : t ≤ m)
    (hL : 1 ≤ L) (hβ : 2 * log L + 3 ≤ β) (ha : 0 ≤ a) (n : Fin (J + 1) → ℝ) (nT : ℝ)
    (hn : ∀ i, n i ≤ a * (E * t * L ^ (J - i.val)) ^ 2) (hnT : nT ≤ a)
    (x : Fin (J + 1) → ℝ) (xT : ℝ)
    (hx : ∀ i, x i = β * (m * (1 + (J - i.val : ℕ)) ^ 2)) (hxT : β * m ≤ xT) :
    (∑ i : Fin (J + 1), C₁ * n i * exp (-x i)) + C₁ * nT * exp (-xT)
      ≤ C₁ * a * (2 * E ^ 2 + 1) * exp (-t) := by
  have hβ1 : 1 ≤ β := by linarith [log_nonneg hL]
  have hterm (i : Fin (J + 1)) : C₁ * n i * exp (-x i)
      ≤ C₁ * a * E ^ 2 * exp (-t) * (1 / 2) ^ (J - i.val) := by
    set k := J - i.val with hk
    have h1 := term_le ht hm hL hβ k
    rw [hx i, ← hk]
    have h2 : C₁ * n i ≤ C₁ * (a * (E * t * L ^ k) ^ 2) :=
      mul_le_mul_of_nonneg_left (hn i) hC₁
    refine (mul_le_mul_of_nonneg_right h2 (exp_nonneg _)).trans ?_
    have e : C₁ * (a * (E * t * L ^ k) ^ 2) * exp (-(β * (m * (1 + k) ^ 2)))
        = C₁ * a * E ^ 2 * (t ^ 2 * L ^ (2 * k) * exp (-(β * (m * (1 + k) ^ 2)))) := by
      rw [pow_mul']
      ring
    rw [e, mul_assoc (C₁ * a * E ^ 2)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum : ∑ i : Fin (J + 1), C₁ * n i * exp (-x i) ≤ C₁ * a * E ^ 2 * exp (-t) * 2 := by
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_half_depth_le J) (by positivity)
  have hlast : C₁ * nT * exp (-xT) ≤ C₁ * a * exp (-t) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hnT hC₁) ?_ (exp_nonneg _) (by positivity)
    rw [exp_le_exp, neg_le_neg_iff]
    refine le_trans ?_ hxT
    exact hm.trans (le_mul_of_one_le_left (by linarith) hβ1)
  have e : C₁ * a * (2 * E ^ 2 + 1) * exp (-t)
      = C₁ * a * E ^ 2 * exp (-t) * 2 + C₁ * a * exp (-t) := by ring
  rw [e]
  exact add_le_add hsum hlast

end SigmaModel.CalForwardCompose
