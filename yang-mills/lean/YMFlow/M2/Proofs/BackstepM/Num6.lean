module

public import YMFlow.M2.Proofs.BackstepM.Num
public import YMFlow.M2.Proofs.BackstepM.Num4
public import YMFlow.M2.Proofs.BackstepM.Num5

/-!
# BackstepM, helper: the numbers of Steps 3 and 4

Comparison of the powers and logarithms of `α = β_{m'} ∈ [x/2, x]` with those of `x = β_m`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open Filter

/-- `α^a ≤ 2^{|a|} x^a` for `x/2 ≤ α ≤ x`. -/
theorem rpow_between {x α : ℝ} (hx : 0 < x) (h1 : x / 2 ≤ α) (h2 : α ≤ x) (a : ℝ) :
    α ^ a ≤ 2 ^ |a| * x ^ a := by
  have hα : 0 < α := lt_of_lt_of_le (by positivity) h1
  rcases le_total 0 a with ha | ha
  · refine (Real.rpow_le_rpow hα.le h2 ha).trans ?_
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg _))
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 ha).trans (le_of_eq ?_)
    rw [Real.div_rpow hx.le (by norm_num), abs_of_nonpos ha, Real.rpow_neg (by norm_num)]
    field_simp

/-- `(1 + (log α)^{10})^D ≤ x^δ`. -/
theorem ev_polylog (C : ℝ) (hC : 0 ≤ C) (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ α, x / 2 ≤ α → α ≤ x → C * (1 + Real.log α ^ (10 : ℝ)) ^ D ≤ x ^ δ := by
  filter_upwards [ev_const_logpow_le (C * 2 ^ D) (10 * D) hδ,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with x h hL hx α h1 h2
  obtain ⟨h3, h4⟩ := log_between hL h1 h2 hx
  refine le_trans ?_ h
  rw [mul_assoc, pow_mul, ← mul_pow]
  have e : Real.log α ^ (10 : ℝ) = Real.log α ^ 10 := by exact_mod_cast Real.rpow_natCast (Real.log α) 10
  rw [e]
  have h0 : 0 ≤ Real.log α := by linarith
  have h5 : Real.log α ^ 10 ≤ Real.log x ^ 10 := pow_le_pow_left₀ h0 h4 _
  have h6 : (1 : ℝ) ≤ Real.log x ^ 10 := one_le_pow₀ (by linarith)
  have h7 : (0 : ℝ) ≤ Real.log α ^ 10 := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC

/-- The exponentially small terms of Step 3. -/
theorem ev_exp_radius {c : ℝ} (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C) (D : ℕ) (v : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ α, x / 2 ≤ α → α ≤ x → ∀ r : ℝ, Real.log x ^ 6 ≤ r →
      Real.exp (-(c * r)) * (C * (1 + Real.log α ^ (10 : ℝ)) ^ D) ≤ x ^ (-v) := by
  filter_upwards [ev_polylog C hC D one_pos, ev_exp_logpow_small 1 1 v hc (b := 6) (by norm_num),
    eventually_gt_atTop 0] with x h h' hx α h1 h2 r hr
  refine le_trans ?_ h'
  rw [one_mul, mul_comm]
  refine mul_le_mul (h α h1 h2) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  exact neg_le_neg (mul_le_mul_of_nonneg_left hr hc.le)

/-- `(1 + 2√α)^D ≤ 3^D x^D` for `0 ≤ α ≤ x`, `1 ≤ x`. -/
theorem one_add_sqrt_pow_le {x α : ℝ} (hx : 1 ≤ x) (h2 : α ≤ x) (D : ℕ) :
    (1 + 2 * Real.sqrt α) ^ D ≤ 3 ^ D * x ^ (D : ℝ) := by
  rw [Real.rpow_natCast, ← mul_pow]
  have h3 : Real.sqrt α ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- The probability of `𝒰ᶜ` beats the powers. -/
theorem ev_compl {c : ℝ} (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C) (D : ℕ) (v : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ α, α ≤ x →
      C * (1 + 2 * Real.sqrt α) ^ D * Real.exp (-(c * Real.log x ^ 4)) ≤ x ^ (-v) := by
  filter_upwards [ev_exp_logpow_small (C * 3 ^ D) D v hc (b := 4) (by norm_num),
    eventually_ge_atTop 1] with x h hx α h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_add_sqrt_pow_le hx h2 D) hC

/-- The probability of the bad event beats the powers (12:184-186). -/
theorem ev_bad {p : ℝ} (hp : 0 < p) (C : ℝ) (hC : 0 ≤ C) (D : ℕ) (v : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ α, x / 2 ≤ α → α ≤ x →
      C * (1 + 2 * Real.sqrt α) ^ D *
        Real.exp ((Real.log α ^ (10 : ℝ) - Real.log α ^ ((10 : ℝ) + 1)) * (1 / p)) ≤ x ^ (-v) := by
  filter_upwards [ev_exp_logpow_small (C * 3 ^ D) D v (c := 1 / p / 4) (by positivity) (b := 2) le_rfl,
    eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4)] with x h hx hL α h1 h2
  obtain ⟨h3, h4⟩ := log_between (by linarith) h1 h2 (by linarith)
  have e : Real.log α ^ (10 : ℝ) = Real.log α ^ 10 := by exact_mod_cast Real.rpow_natCast (Real.log α) 10
  have e' : Real.log α ^ ((10 : ℝ) + 1) = Real.log α ^ 11 := by
    rw [show (10 : ℝ) + 1 = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set l := Real.log α
  have hl : 2 ≤ l := by linarith
  have h5 : (Real.log x / 2) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
  have h6 : l ^ 2 ≤ l ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h7 : l ^ 10 * 2 ≤ l ^ 10 * l := mul_le_mul_of_nonneg_left hl (by positivity)
  have h8 : l ^ 10 - l ^ 11 ≤ -(Real.log x ^ 2 / 4) := by
    have : l ^ 11 = l ^ 10 * l := pow_succ l 10
    have : (Real.log x / 2) ^ 2 = Real.log x ^ 2 / 4 := by ring
    linarith
  rw [e, e']
  have h9 : (l ^ 10 - l ^ 11) * (1 / p) ≤ -(1 / p / 4 * Real.log x ^ 2) := by
    refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans (le_of_eq (by ring))
  refine le_trans (mul_le_mul ?_ (Real.exp_le_exp.2 h9) (Real.exp_pos _).le (by positivity)) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_add_sqrt_pow_le hx h2 D) hC

end YMFlow.M2.Proofs.BackstepM
