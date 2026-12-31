module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Backstep, helper: elementary asymptotics (Step 7 of the note)

With `x = log β_M` and `E = e^{(-1/2+ε₁)x}`: the elementary estimates used to bound each term of the
left side by `K x^k E`, and `K x^k ≤ e^{ε₁x}` for large `x`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open Filter

theorem ev_poly_exp (k : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in atTop, a * x ^ k ≤ Real.exp (δ * x) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hδ)
  have hpos : 0 < δ ^ k / (|a| + 1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos), eventually_ge_atTop 0] with x hx hx0
  simp only [Function.comp_apply, id] at hx
  rw [mul_pow, lt_div_iff₀ (by positivity)] at hx
  have he : Real.exp (-(δ * x)) * Real.exp (δ * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hk : 0 < δ ^ k := by positivity
  have h1 : (|a| + 1) * x ^ k ≤ Real.exp (δ * x) := by
    have h2 : δ ^ k * ((|a| + 1) * x ^ k * Real.exp (-(δ * x))) < δ ^ k * 1 := by
      calc δ ^ k * ((|a| + 1) * x ^ k * Real.exp (-(δ * x)))
          = δ ^ k * x ^ k * Real.exp (-(δ * x)) * (|a| + 1) := by ring
        _ < δ ^ k := hx
        _ = δ ^ k * 1 := (mul_one _).symm
    have h3 := lt_of_mul_lt_mul_left h2 hk.le
    have h4 : (|a| + 1) * x ^ k * Real.exp (-(δ * x)) * Real.exp (δ * x) ≤
        1 * Real.exp (δ * x) := by gcongr
    rwa [mul_assoc, he, mul_one, one_mul] at h4
  have : a * x ^ k ≤ (|a| + 1) * x ^ k := by
    have : 0 ≤ x ^ k := by positivity
    nlinarith [le_abs_self a]
  linarith

theorem ev_le_pow {k : ℕ} (hk : k ≠ 0) (a : ℝ) : ∀ᶠ x : ℝ in atTop, a ≤ x ^ k :=
  (tendsto_pow_atTop hk).eventually (eventually_ge_atTop a)

variable {x ε₁ : ℝ}

theorem exp_neg_le_E (hx : 0 ≤ x) (hε : 0 ≤ ε₁) :
    Real.exp (-x) ≤ Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) :=
  Real.exp_le_exp.2 (by nlinarith)

theorem rpow_le_E {α z : ℝ} (hx : 0 ≤ x) (hα : Real.exp x / 2 ≤ α) (hz0 : z ≤ 0) (hz1 : -1 ≤ z)
    (hz : z ≤ -(1 / 2 : ℝ) + ε₁) :
    α ^ z ≤ 2 * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := by
  have hpos : 0 < Real.exp x / 2 := by positivity
  refine (Real.rpow_le_rpow_of_nonpos hpos hα hz0).trans ?_
  rw [Real.div_rpow (Real.exp_pos x).le zero_le_two, ← Real.exp_mul]
  have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ z := Real.rpow_le_rpow_of_exponent_le one_le_two hz1
  have h2' : (1 / 2 : ℝ) ≤ 2 ^ z := by
    rw [Real.rpow_neg_one] at h2; linarith
  have h2p : 0 < (2 : ℝ) ^ z := by positivity
  rw [div_le_iff₀ h2p]
  have he : Real.exp (x * z) ≤ Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) :=
    Real.exp_le_exp.2 (by nlinarith)
  have : 0 < Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := Real.exp_pos _
  nlinarith

theorem log_bounds {α : ℝ} (hx : 10 ≤ x) (hlo : Real.exp x / 2 ≤ α) (hhi : α ≤ Real.exp x) :
    9 / 10 * x ≤ Real.log α ∧ Real.log α ≤ x := by
  have hpos : 0 < Real.exp x / 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_log hpos hlo
    rw [Real.log_div (Real.exp_pos x).ne' two_ne_zero, Real.log_exp] at h1
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  · have := Real.log_le_log (hpos.trans_le hlo) hhi
    rwa [Real.log_exp] at this

theorem rpow_ten {ℓ : ℝ} : ℓ ^ (10 : ℝ) = ℓ ^ (10 : ℕ) := by
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rpow_eleven {ℓ : ℝ} : ℓ ^ ((10 : ℝ) + 1) = ℓ ^ (11 : ℕ) := by
  rw [show (10 : ℝ) + 1 = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rpow_27 {ℓ : ℝ} : ℓ ^ (2 * (10 : ℝ) + 7) = ℓ ^ (27 : ℕ) := by
  rw [show 2 * (10 : ℝ) + 7 = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem J_le {ℓ : ℝ} (hx : 10 ≤ x) (hℓ : 9 / 10 * x ≤ ℓ) :
    Real.exp (ℓ ^ (10 : ℝ) - ℓ ^ ((10 : ℝ) + 1)) ≤ Real.exp (-x) * Real.exp (-(2 * x)) := by
  rw [rpow_ten, rpow_eleven, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hℓ9 : 9 ≤ ℓ := by linarith
  have h1 : ℓ ^ 2 ≤ ℓ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : ℓ ^ 11 = ℓ ^ 10 * ℓ := pow_succ _ _
  have h3 : (9 / 10 * x) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by positivity) hℓ 2
  have h4 : 0 ≤ ℓ ^ 10 := by positivity
  nlinarith

theorem sqrt_pow_le {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα : α ≤ Real.exp x) (hx : 0 ≤ x) :
    (1 + C₀ * Real.sqrt α) ^ 4 ≤ (1 + C₀) ^ 4 * Real.exp (2 * x) := by
  have h1 : Real.sqrt α ≤ Real.exp (x / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt hα
  have h2 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  have h3 : 1 + C₀ * Real.sqrt α ≤ (1 + C₀) * Real.exp (x / 2) := by nlinarith
  have h4 : Real.exp (2 * x) = Real.exp (x / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h3 4

end YMFlow.M1.Backstep
