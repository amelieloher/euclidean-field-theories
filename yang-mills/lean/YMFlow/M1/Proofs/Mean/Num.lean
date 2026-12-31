module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mean: the numerical estimate of the four error terms

For `R` between `α² e^T` and `2 α² e^T`, `T = (log α)^{D+3}`, and `α τ² ≥ c² exp(2 (log log α)²)`, the four terms
of the bound of one flow add up to at most `e^{-T}` when `α` is large (`E1`, `E2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Mean

theorem exp_product_le_one {K k W X α : ℝ} (hK : 0 < K) (hα : 0 < α) (h : Real.log K + k * Real.log α + W ≤ X) :
    K * α ^ k * Real.exp W * Real.exp (-X) ≤ 1 := by
  have : K * α ^ k * Real.exp W * Real.exp (-X) = Real.exp (Real.log K + k * Real.log α + W + -X) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hK, mul_comm k, ← Real.rpow_def_of_pos hα]
  rw [this]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem le_exp_neg_of {x c T : ℝ} (h : x * Real.exp T ≤ c) : x ≤ c * Real.exp (-T) := by
  calc x = x * Real.exp T * Real.exp (-T) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ c * Real.exp (-T) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem num_bound {α T τ Cp Cm Ccu ct Ct ca : ℝ} {R : ℕ} (hα : 3 ≤ α) (hT0 : 0 ≤ T)
    (hCp : 0 ≤ Cp) (hCm : 1 ≤ Cm) (hct : 0 < ct) (hca : 0 < ca)
    (hτ : ca ^ 2 * Real.exp (2 * Real.log (Real.log α) ^ 2) ≤ α * τ ^ 2)
    (hR1 : α ^ 2 * Real.exp T ≤ R) (hR2 : (R : ℝ) ≤ 2 * α ^ 2 * Real.exp T)
    (hE1 : 8 * Ccu ≤ α)
    (hE2 : max (Real.log (24 * (Cp + 1))) (Real.log (1152 * Cm)) + (9 + |Ct|) * Real.log α + 5 * T ≤
      (ct * ca ^ 2 / 64) * Real.exp (2 * Real.log (Real.log α) ^ 2)) :
    6 * (Cp + 1) * α ^ 2 * (α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 4)))) +
        Real.exp (-(Cm * α * (R : ℝ) ^ 4)) +
        18 * (Cm * α * (R : ℝ) ^ 4) * (α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 64)))) +
        2 * Ccu * α / R ≤ Real.exp (-T) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 ≤ α := by linarith
  have hlogα : 0 ≤ Real.log α := Real.log_nonneg hα1
  set P₀ := Real.exp (2 * Real.log (Real.log α) ^ 2) with hP₀
  set c' := ct * ca ^ 2 / 64 with hc'
  have hc'0 : 0 < c' := by positivity
  have hEt : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  have hpowα : α ^ Ct ≤ α ^ |Ct| := Real.rpow_le_rpow_of_exponent_le hα1 (le_abs_self _)
  -- the exponentials
  have hexp : ∀ s : ℝ, 0 < s → s ≤ 64 → Real.exp (-(ct * α * (τ ^ 2 / s))) ≤ Real.exp (-(c' * P₀)) := by
    intro s hs hs64
    refine Real.exp_le_exp.2 ?_
    have h1 : c' * P₀ * 64 = ct * (ca ^ 2 * P₀) := by rw [hc']; ring
    have h2 : ct * (ca ^ 2 * P₀) ≤ ct * (α * τ ^ 2) := mul_le_mul_of_nonneg_left hτ hct.le
    have h3 : ct * α * (τ ^ 2 / s) = ct * (α * τ ^ 2) / s := by ring
    have h4 : c' * P₀ ≤ ct * (α * τ ^ 2) / s := by
      rw [le_div_iff₀ hs]
      have : 0 ≤ c' * P₀ := by positivity
      nlinarith
    linarith
  set E₁ := Real.exp (-(c' * P₀)) with hE₁
  have hE₁0 : 0 < E₁ := Real.exp_pos _
  have hR0 : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) hR1
  have hRT : 1 ≤ α ^ 2 * Real.exp T := by
    have : (1 : ℝ) ≤ α ^ 2 := one_le_pow₀ hα1
    have h2 : 1 ≤ Real.exp T := Real.one_le_exp hT0
    nlinarith
  -- term 1
  have t1 : 6 * (Cp + 1) * α ^ 2 * (α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 4)))) ≤ Real.exp (-T) / 4 := by
    have h1 := exp_product_le_one (K := 24 * (Cp + 1)) (k := 2 + |Ct|) (W := T) (X := c' * P₀) (α := α)
      (by positivity) hα0 (by
        have := le_max_left (Real.log (24 * (Cp + 1))) (Real.log (1152 * Cm))
        nlinarith)
    have h2 : α ^ (2 + |Ct|) = α ^ 2 * α ^ |Ct| := by
      rw [Real.rpow_add hα0]; norm_cast
    rw [h2] at h1
    have h3 : Real.exp (-(ct * α * (τ ^ 2 / 4))) ≤ E₁ := hexp 4 (by norm_num) (by norm_num)
    have h4 : α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 4))) ≤ α ^ |Ct| * E₁ :=
      mul_le_mul hpowα h3 (Real.exp_pos _).le (by positivity)
    have h5 : 6 * (Cp + 1) * α ^ 2 * (α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 4)))) ≤
        6 * (Cp + 1) * α ^ 2 * (α ^ |Ct| * E₁) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 6 * (Cp + 1) * α ^ 2 * (α ^ |Ct| * E₁) * Real.exp T ≤ 1 / 4 := by
      have : 6 * (Cp + 1) * α ^ 2 * (α ^ |Ct| * E₁) * Real.exp T =
          24 * (Cp + 1) * (α ^ 2 * α ^ |Ct|) * Real.exp T * E₁ / 4 := by ring
      rw [this]; linarith
    have := le_exp_neg_of h6
    linarith
  -- term 3
  have t3 : 18 * (Cm * α * (R : ℝ) ^ 4) * (α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 64)))) ≤
      Real.exp (-T) / 4 := by
    have hCm0 : 0 < Cm := by linarith
    have hR4 : (R : ℝ) ^ 4 ≤ 16 * α ^ 8 * Real.exp T ^ 4 := by
      have := pow_le_pow_left₀ hR0.le hR2 4
      calc (R : ℝ) ^ 4 ≤ (2 * α ^ 2 * Real.exp T) ^ 4 := this
        _ = 16 * α ^ 8 * Real.exp T ^ 4 := by ring
    have h1 := exp_product_le_one (K := 1152 * Cm) (k := 9 + |Ct|) (W := 5 * T) (X := c' * P₀) (α := α)
      (by positivity) hα0 (by
        have := le_max_right (Real.log (24 * (Cp + 1))) (Real.log (1152 * Cm))
        nlinarith)
    have h2 : α ^ (9 + |Ct|) = α ^ 9 * α ^ |Ct| := by
      rw [Real.rpow_add hα0]; norm_cast
    have e5 : Real.exp (5 * T) = Real.exp T ^ 4 * Real.exp T := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h2, e5] at h1
    have h3 : Real.exp (-(ct * α * (τ ^ 2 / 64))) ≤ E₁ := hexp 64 (by norm_num) le_rfl
    have h4 : α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 64))) ≤ α ^ |Ct| * E₁ :=
      mul_le_mul hpowα h3 (Real.exp_pos _).le (by positivity)
    have h5 : 18 * (Cm * α * (R : ℝ) ^ 4) * (α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 64)))) ≤
        18 * (Cm * α * (16 * α ^ 8 * Real.exp T ^ 4)) * (α ^ |Ct| * E₁) := by
      refine mul_le_mul (by gcongr) h4 (by positivity) (by positivity)
    have h6 : 18 * (Cm * α * (16 * α ^ 8 * Real.exp T ^ 4)) * (α ^ |Ct| * E₁) * Real.exp T ≤ 1 / 4 := by
      have : 18 * (Cm * α * (16 * α ^ 8 * Real.exp T ^ 4)) * (α ^ |Ct| * E₁) * Real.exp T =
          1152 * Cm * (α ^ 9 * α ^ |Ct|) * (Real.exp T ^ 4 * Real.exp T) * E₁ / 4 := by ring
      rw [this]; linarith
    have := le_exp_neg_of h6
    linarith
  -- term 2
  have t2 : Real.exp (-(Cm * α * (R : ℝ) ^ 4)) ≤ Real.exp (-T) / 4 := by
    have hexT : Real.exp T ≤ R := by
      have h1 : (1 : ℝ) ≤ α ^ 2 := one_le_pow₀ hα1
      have h2 : 1 * Real.exp T ≤ α ^ 2 * Real.exp T :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
      linarith
    have hR4 : Real.exp T ^ 4 ≤ (R : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos T).le hexT 4
    have hT4 : 1 + 4 * T ≤ Real.exp T ^ 4 := by
      have h1 := Real.add_one_le_exp (4 * T)
      have h2 : Real.exp (4 * T) = Real.exp T ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hge : T + 2 ≤ Cm * α * (R : ℝ) ^ 4 := by
      have h1 : 3 ≤ Cm * α := by nlinarith
      have h2 : 3 * (R : ℝ) ^ 4 ≤ Cm * α * (R : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    have he2 : Real.exp (-2) ≤ 1 / 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      nlinarith
    calc Real.exp (-(Cm * α * (R : ℝ) ^ 4)) ≤ Real.exp (-T + -2) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-T) * Real.exp (-2) := Real.exp_add _ _
      _ ≤ Real.exp (-T) * (1 / 4) := mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
      _ = Real.exp (-T) / 4 := by ring
  -- term 4
  have t4 : 2 * Ccu * α / R ≤ Real.exp (-T) / 4 := by
    have h1 : 2 * Ccu * α / R ≤ 1 / (4 * Real.exp T) := by
      rw [div_le_div_iff₀ hR0 (by positivity)]
      have : 2 * Ccu * α * (4 * Real.exp T) = 8 * Ccu * (α * Real.exp T) := by ring
      rw [this]
      have h2 : 8 * Ccu * (α * Real.exp T) ≤ α * (α * Real.exp T) :=
        mul_le_mul_of_nonneg_right hE1 (by positivity)
      have h3 : α * (α * Real.exp T) = α ^ 2 * Real.exp T := by ring
      linarith
    have : 1 / (4 * Real.exp T) = Real.exp (-T) / 4 := by
      rw [Real.exp_neg]; field_simp
    linarith
  linarith

end YMFlow.M1.Mean
