module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# PolyZero, helper: the asymptotics in `x = log α`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open Filter Topology

theorem poly_small (P q κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, P * (x ^ q * Real.exp (-κ * x)) ≤ 1 / 3 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q κ hκ).const_mul P
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).mono fun x hx => hx.le

/-- the three smallness conditions, in the exact shape used by the quantitative bound. -/
theorem asymp_near (ε₁ P p : ℝ) (hε : 0 < ε₁) :
    ∀ᶠ x : ℝ in atTop, P * x ^ p * Real.exp (-(ε₁ / 2) * x) ≤ 1 / 3 := by
  filter_upwards [poly_small P p (ε₁ / 2) (half_pos hε)] with x hx
  rw [mul_assoc]; exact hx

theorem asymp_far (ν P q : ℝ) (hν : 0 < ν) :
    ∀ᶠ x : ℝ in atTop, P * x ^ q * Real.exp (-(ν / 4) * x ^ 5) ≤ 1 / 3 * Real.exp (-(1 / 2) * x) := by
  have h4 : ∀ᶠ x : ℝ in atTop, 10 / ν ≤ x ^ 4 :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).eventually_ge_atTop _
  filter_upwards [poly_small P q 2 two_pos, h4, eventually_ge_atTop (1 : ℝ)] with x hx h4 h1
  have hx0 : 0 < x := by linarith
  have h5 : 5 / 2 * x ≤ ν / 4 * x ^ 5 := by
    have : 10 ≤ ν * x ^ 4 := by
      have := mul_le_mul_of_nonneg_left h4 hν.le
      rwa [mul_div_cancel₀ _ hν.ne'] at this
    nlinarith [pow_pos hx0 4]
  have hxq : 0 ≤ x ^ q := Real.rpow_nonneg hx0.le _
  have e1 : Real.exp (-(ν / 4) * x ^ 5) ≤ Real.exp (-2 * x) * Real.exp (-(1 / 2) * x) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  by_cases hP0 : 0 ≤ P
  · calc P * x ^ q * Real.exp (-(ν / 4) * x ^ 5)
        ≤ P * x ^ q * (Real.exp (-2 * x) * Real.exp (-(1 / 2) * x)) :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg hP0 hxq)
      _ = (P * (x ^ q * Real.exp (-2 * x))) * Real.exp (-(1 / 2) * x) := by ring
      _ ≤ 1 / 3 * Real.exp (-(1 / 2) * x) :=
          mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  · push Not at hP0
    have : P * x ^ q * Real.exp (-(ν / 4) * x ^ 5) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hP0.le hxq) (Real.exp_pos _).le
    exact this.trans (by positivity)

theorem asymp_one (D P r : ℝ) (hD : 6 ≤ D) :
    ∀ᶠ x : ℝ in atTop, P * x ^ r * Real.exp (x ^ D - x ^ (D + 1)) ≤
      1 / 3 * Real.exp (-(1 / 2) * x) := by
  filter_upwards [poly_small P r 2 two_pos, eventually_ge_atTop (2 : ℝ)] with x hx h2
  have hx0 : 0 < x := by linarith
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg hx0.le _
  have h6 : x ^ (6 : ℕ) ≤ x ^ D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hD)
  have h64 : (64 : ℝ) ≤ x ^ (6 : ℕ) := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
  have hD1 : x ^ (D + 1) = x ^ D * x := Real.rpow_add_one hx0.ne' D
  have hexp : x ^ D - x ^ (D + 1) ≤ -2 * x + -(1 / 2) * x := by
    rw [hD1]; nlinarith
  have e1 : Real.exp (x ^ D - x ^ (D + 1)) ≤ Real.exp (-2 * x) * Real.exp (-(1 / 2) * x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  by_cases hP0 : 0 ≤ P
  · calc P * x ^ r * Real.exp (x ^ D - x ^ (D + 1))
        ≤ P * x ^ r * (Real.exp (-2 * x) * Real.exp (-(1 / 2) * x)) :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg hP0 hxr)
      _ = (P * (x ^ r * Real.exp (-2 * x))) * Real.exp (-(1 / 2) * x) := by ring
      _ ≤ 1 / 3 * Real.exp (-(1 / 2) * x) :=
          mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  · push Not at hP0
    have : P * x ^ r * Real.exp (x ^ D - x ^ (D + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hP0.le hxr) (Real.exp_pos _).le
    exact this.trans (by positivity)

end YMFlow.M1.PolyZero
