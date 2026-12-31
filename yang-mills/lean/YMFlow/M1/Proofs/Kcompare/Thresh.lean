module

public import YMFlow.M1.Proofs.Kcompare.Large

/-!
# Kcompare, helper: the real inequalities of Step 1 for large `α`

With `x = log α`: `4 ≤ x`; `2x^10 < e^{cα}`; `β'^{-1/2}(log β')² ≤ τ'` when
`c_K ≤ τ' β'^{1/2} e^{-(log log β')²}`; `16 x^40 α^C e^{-c(log β')^4} ≤ 1/2`; `6√2 α^{-1/2} x^8 < c₁`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

/-- `y² - 2y ≥ log(1/c)` for `y ≥ 2 + |log c|`, in the form `exp(2y) ≤ c exp(y²)`. -/
theorem exp_two_le {c y : ℝ} (hc : 0 < c) (hy : 2 + |Real.log c| ≤ y) :
    Real.exp (2 * y) ≤ c * Real.exp (y ^ 2) := by
  have h1 : 2 * y - Real.log c ≤ y ^ 2 := by
    have ha := neg_abs_le (Real.log c)
    have hy0 : 0 ≤ |Real.log c| := abs_nonneg _
    nlinarith
  calc Real.exp (2 * y) = Real.exp (Real.log c) * Real.exp (2 * y - Real.log c) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ c * Real.exp (y ^ 2) := by
        rw [Real.exp_log hc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hc.le

/-- The threshold of `t ≤ τ'`: for `β'` large, `β'^{-1/2}(log β')² ≤ τ'`. -/
theorem t_le_tau {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 3 ≤ A ∧ ∀ β τ : ℝ, A ≤ β →
    c ≤ τ * β ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log β) ^ 2)) →
    β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 2 ≤ τ := by
  set Y : ℝ := 2 + |Real.log c|
  refine ⟨max 3 (Real.exp (Real.exp Y)), le_max_left _ _, fun β τ hβ hτ => ?_⟩
  have hβ3 : 3 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hβe : Real.exp (Real.exp Y) ≤ β := (le_max_right _ _).trans hβ
  have hl : Real.exp Y ≤ Real.log β := by
    rw [← Real.log_exp (Real.exp Y)]; exact Real.log_le_log (Real.exp_pos _) hβe
  have hlpos : 0 < Real.log β := lt_of_lt_of_le (Real.exp_pos _) hl
  have hll : Y ≤ Real.log (Real.log β) := by
    rw [← Real.log_exp Y]; exact Real.log_le_log (Real.exp_pos _) hl
  have key := exp_two_le hc hll
  rw [show 2 * Real.log (Real.log β) = Real.log (Real.log β ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)] at key
  have hsq : 0 < β ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ0 _
  have hE : 0 < Real.exp (Real.log (Real.log β) ^ 2) := Real.exp_pos _
  have h2 : c * Real.exp (Real.log (Real.log β) ^ 2) ≤ τ * β ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hτ hE.le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have h3 : Real.log β ^ 2 ≤ τ * β ^ (1 / 2 : ℝ) := key.trans h2
  have hinv : β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hβ0]; norm_num
  calc β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 2 ≤ β ^ (-(1 / 2 : ℝ)) * (τ * β ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hβ0.le _)
    _ = τ := by rw [mul_comm τ, ← mul_assoc, hinv, one_mul]

/-- `2 (log α)^10 < exp(cα)` for large `α`. -/
theorem log10_lt_exp {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 3 ≤ A ∧ ∀ α : ℝ, A ≤ α →
    2 * Real.log α ^ 10 < Real.exp (c * α) := by
  obtain ⟨A₁, hA₁, h₁⟩ := log_pow_le_rpow 10 one_pos
  refine ⟨max (max A₁ 3) (8 / c ^ 2 + 1), le_trans (le_max_right _ _) (le_max_left _ _),
    fun α hα => ?_⟩
  have hα1 : A₁ ≤ α := (le_max_left _ _).trans ((le_max_left _ _).trans hα)
  have hα3 : 3 ≤ α := (le_max_right _ _).trans ((le_max_left _ _).trans hα)
  have hα8 : 8 / c ^ 2 + 1 ≤ α := (le_max_right _ _).trans hα
  have h1 : Real.log α ^ 10 ≤ α := by simpa using h₁ α hα1
  have hca : 0 ≤ c * α := by positivity
  have h2 : (c * α) ^ 2 / 2 ≤ Real.exp (c * α) := by
    have := Real.pow_div_factorial_le_exp (x := c * α) hca 2
    simpa using this
  have h3 : 2 * α < (c * α) ^ 2 / 2 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have : 8 / c ^ 2 < α := by linarith
    have h4 : 8 < c ^ 2 * α := by
      rw [div_lt_iff₀ hc2] at this; linarith
    have hα0 : 0 < α := by linarith
    nlinarith
  linarith

/-- `16 (log α)^40 α^C exp(-c (log β')^4) ≤ 1/2` for large `α` and `β' ≥ α/2`. -/
theorem tail_small {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : ∃ A : ℝ, 4 ≤ A ∧ ∀ α β : ℝ, A ≤ α →
    α / 2 ≤ β → 16 * Real.log α ^ 40 * α ^ C * Real.exp (-(c * Real.log β ^ 4)) ≤ 1 / 2 := by
  obtain ⟨A₁, hA₁, h₁⟩ := log_pow_le_rpow 40 one_pos
  set M : ℝ := 16 * 16 * (C + 5) / c + 2 with hMdef
  refine ⟨max (max A₁ 4) (Real.exp (2 * M)), le_trans (le_max_right _ _) (le_max_left _ _),
    fun α β hα hβ => ?_⟩
  have hα1 : A₁ ≤ α := (le_max_left _ _).trans ((le_max_left _ _).trans hα)
  have hα4 : 4 ≤ α := (le_max_right _ _).trans ((le_max_left _ _).trans hα)
  have hαM : Real.exp (2 * M) ≤ α := (le_max_right _ _).trans hα
  have hα0 : 0 < α := by linarith
  set x := Real.log α with hx
  have hxM : 2 * M ≤ x := by rw [hx, ← Real.log_exp (2 * M)]; exact Real.log_le_log (Real.exp_pos _) hαM
  have hM2 : 2 ≤ M := by
    have : 0 ≤ 16 * 16 * (C + 5) / c := div_nonneg (by linarith) hc.le
    linarith
  have hx4 : 4 ≤ x := by linarith
  have h40 : x ^ 40 ≤ α := by simpa using h₁ α hα1
  have hβ0 : 0 < β := by linarith
  have hlb : x / 2 ≤ Real.log β := by
    have h2 : Real.log (α / 2) ≤ Real.log β := Real.log_le_log (by positivity) hβ
    rw [Real.log_div hα0.ne' (by norm_num)] at h2
    have hl2 : Real.log 2 ≤ x / 2 := by
      have : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
      linarith
    linarith
  have hlb4 : (x / 2) ^ 4 ≤ Real.log β ^ 4 := pow_le_pow_left₀ (by linarith) hlb 4
  have hαC : α ^ C = Real.exp (C * x) := by
    rw [Real.rpow_def_of_pos hα0, mul_comm]
  -- 16 x^40 α^C e^{-c L^4} ≤ 16 exp(x) exp(Cx) exp(-c x^4/16)
  have hx4' : x ^ 4 / 16 * c ≥ (C + 5) * x * 16 / 16 := by
    have hx3 : M ≤ x ^ 3 := by
      have h1 : 1 ≤ x ^ 2 := by nlinarith
      have : x ≤ x ^ 3 := by
        have : x * 1 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
        nlinarith
      linarith
    have : 16 * 16 * (C + 5) / c ≤ x ^ 3 := by rw [hMdef] at hx3; linarith
    have h5 : 16 * 16 * (C + 5) ≤ x ^ 3 * c := by rwa [div_le_iff₀ hc] at this
    have hx0 : 0 ≤ x := by linarith
    nlinarith
  have hexp : x ^ 40 * α ^ C * Real.exp (-(c * Real.log β ^ 4)) ≤ Real.exp (-(4 * x)) := by
    have e1 : x ^ 40 ≤ Real.exp x := by
      rw [hx, Real.exp_log hα0]; exact h40
    have e2 : Real.exp (-(c * Real.log β ^ 4)) ≤ Real.exp (-(c * (x / 2) ^ 4)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc x ^ 40 * α ^ C * Real.exp (-(c * Real.log β ^ 4))
        ≤ Real.exp x * Real.exp (C * x) * Real.exp (-(c * (x / 2) ^ 4)) := by
          rw [hαC]
          gcongr
      _ = Real.exp (x + C * x - c * (x / 2) ^ 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(4 * x)) := Real.exp_le_exp.2 (by nlinarith)
  have hsmall : Real.exp (-(4 * x)) ≤ 1 / 32 := by
    have : Real.exp (-(4 * x)) ≤ Real.exp (-16) := Real.exp_le_exp.2 (by linarith)
    refine this.trans ?_
    rw [Real.exp_neg]
    have : (32 : ℝ) ≤ Real.exp 16 := by
      have := Real.pow_div_factorial_le_exp (x := 16) (by norm_num) 2
      norm_num [Nat.factorial] at this; linarith
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    calc (1 / 32 : ℝ)⁻¹ = 32 := by norm_num
      _ ≤ _ := this
  calc 16 * x ^ 40 * α ^ C * Real.exp (-(c * Real.log β ^ 4))
      = 16 * (x ^ 40 * α ^ C * Real.exp (-(c * Real.log β ^ 4))) := by ring
    _ ≤ 16 * (1 / 32) := by gcongr; exact hexp.trans hsmall
    _ = 1 / 2 := by norm_num

/-- `12 α^{-1/2} (log α)^8 < c₁` for large `α`. -/
theorem small_link {c₁ : ℝ} (hc₁ : 0 < c₁) : ∃ A : ℝ, 3 ≤ A ∧ ∀ α : ℝ, A ≤ α →
    12 * α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 8 < c₁ := by
  obtain ⟨A₁, hA₁, h₁⟩ := log_pow_le_rpow 8 (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max (max A₁ 3) ((24 / c₁) ^ 4), le_trans (le_max_right _ _) (le_max_left _ _),
    fun α hα => ?_⟩
  have hα1 : A₁ ≤ α := (le_max_left _ _).trans ((le_max_left _ _).trans hα)
  have hα3 : 3 ≤ α := (le_max_right _ _).trans ((le_max_left _ _).trans hα)
  have hαc : (24 / c₁) ^ 4 ≤ α := (le_max_right _ _).trans hα
  have hα0 : 0 < α := by linarith
  have h8 : Real.log α ^ 8 ≤ α ^ (1 / 4 : ℝ) := h₁ α hα1
  have hq : 24 / c₁ ≤ α ^ (1 / 4 : ℝ) := by
    have : ((24 / c₁) ^ 4) ^ (1 / 4 : ℝ) ≤ α ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hαc (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by
      norm_num, Real.rpow_one] at this
  have hq0 : 0 < α ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hα0 _
  have hsplit : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ) = (α ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hα0, ← Real.rpow_neg hα0.le]; norm_num
  have hpos : 0 ≤ α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hα0.le _
  calc 12 * α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 8 ≤ 12 * α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ) := by
        gcongr
    _ = 12 * (α ^ (1 / 4 : ℝ))⁻¹ := by rw [mul_assoc, hsplit]
    _ ≤ 12 * (24 / c₁)⁻¹ := by gcongr
    _ = c₁ / 2 := by field_simp; ring
    _ < c₁ := by linarith

end YMFlow.M1.Kcompare
