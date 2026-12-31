module

public import YMFlow.M1.Proofs.Backstep.Asym

/-!
# Backstep, helper: each term of the bound is at most `K x^k e^{(-1/2+ε₁)x}` (Step 7 of the note)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

variable {x ε₁ : ℝ}

theorem R_le (hx : 1 ≤ x) {R : ℝ} (hR : R ≤ x ^ 6 + 1) : R ≤ 2 * x ^ 6 := by
  have : 1 ≤ x ^ 6 := one_le_pow₀ hx
  linarith

theorem pow_le_pow165 (hx : 1 ≤ x) {k : ℕ} (hk : k ≤ 165) : x ^ k ≤ x ^ 165 :=
  pow_le_pow_right₀ hx hk

/-- The term of Statement 8.3. -/
theorem K2_le {Ctp ν R ℓ s : ℝ} (hx : 10 ≤ x) (hε : 0 ≤ ε₁) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ x)
    (hR0 : 0 ≤ R) (hR : R ≤ x ^ 6 + 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x)) (hνR : x ≤ ν * R / 2) :
    max Ctp 0 * ((R * (2 * ℓ ^ (2 * (10 : ℝ) + 7))) ^ (4 + 1) * s +
        (2 * ℓ ^ (2 * (10 : ℝ) + 7)) ^ 4 * Real.exp (-(ν * R / 2))) ≤
      max Ctp 0 * 2064 * x ^ 165 * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := by
  rw [rpow_27]
  set E := Real.exp ((-(1 / 2 : ℝ) + ε₁) * x)
  have hx0 : 0 ≤ x := by linarith
  have hR2 := R_le (by linarith) hR
  have hℓ27 : ℓ ^ 27 ≤ x ^ 27 := pow_le_pow_left₀ hℓ0 hℓ 27
  have hA : R * (2 * ℓ ^ 27) ≤ 4 * x ^ 33 := by
    calc R * (2 * ℓ ^ 27) ≤ (2 * x ^ 6) * (2 * x ^ 27) := by gcongr
      _ = 4 * x ^ 33 := by ring
  have hA5 : (R * (2 * ℓ ^ 27)) ^ (4 + 1) ≤ 1024 * x ^ 165 := by
    calc (R * (2 * ℓ ^ 27)) ^ (4 + 1) ≤ (4 * x ^ 33) ^ (4 + 1) :=
          pow_le_pow_left₀ (by positivity) hA _
      _ = 1024 * x ^ 165 := by ring
  have hB4 : (2 * ℓ ^ 27) ^ 4 ≤ 16 * x ^ 165 := by
    calc (2 * ℓ ^ 27) ^ 4 ≤ (2 * x ^ 27) ^ 4 := pow_le_pow_left₀ (by positivity) (by gcongr) _
      _ = 16 * x ^ 108 := by ring
      _ ≤ 16 * x ^ 165 := by
        have := pow_le_pow165 (x := x) (k := 108) (by linarith) (by norm_num); linarith
  have hE : Real.exp (-(ν * R / 2)) ≤ E :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_E hx0 hε)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hx165 : 0 ≤ x ^ 165 := by positivity
  have hsum : (R * (2 * ℓ ^ 27)) ^ (4 + 1) * s + (2 * ℓ ^ 27) ^ 4 * Real.exp (-(ν * R / 2)) ≤
      2064 * x ^ 165 * E := by
    calc _ ≤ (1024 * x ^ 165) * (2 * E) + (16 * x ^ 165) * E := by
          gcongr
      _ = 2064 * x ^ 165 * E := by ring
  calc _ ≤ max Ctp 0 * (2064 * x ^ 165 * E) := by gcongr
    _ = _ := by ring

/-- The term of the Gaussian bridge. -/
theorem K4_le {CG C c Sp w ν R r b Lc : ℝ} (hx : 10 ≤ x) (hε : 0 ≤ ε₁) (hCG : 0 ≤ CG)
    (hC : 0 ≤ C) (hSp : 0 ≤ Sp) (hR0 : 0 ≤ R) (hR : R ≤ x ^ 6 + 1) (hr0 : 0 ≤ r)
    (hr : r ≤ x ^ 10) (hw0 : 0 ≤ w) {W : ℝ} (hw : w ≤ W * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x))
    (hLc : x ≤ c * (Lc - 1 - (2 * b * R + 2 * b))) (hνR : x ≤ ν * R) :
    CG * (4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 3 *
        ((4 * (2 * R + 1) ^ 4 * r + 1) * (C * Sp *
          Real.exp (-(c * (Lc - 1 - (2 * b * R + 2 * b)))) + C * w)) +
      CG * (4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 4 * Real.exp (-(ν * R)) ≤
      (CG * (2501 * C + 2) ^ 3 * 2501 * (C * Sp + C * W) + CG * (2501 * C + 2) ^ 4) * x ^ 136 *
        Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := by
  set E := Real.exp ((-(1 / 2 : ℝ) + ε₁) * x)
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx6 : 1 ≤ x ^ 6 := one_le_pow₀ hx1
  have hx34 : 1 ≤ x ^ 34 := one_le_pow₀ hx1
  have h2R : 2 * R + 1 ≤ 5 * x ^ 6 := by linarith
  have hnB : 4 * (2 * R + 1) ^ 4 ≤ 2500 * x ^ 24 := by
    calc 4 * (2 * R + 1) ^ 4 ≤ 4 * (5 * x ^ 6) ^ 4 := by gcongr
      _ = 2500 * x ^ 24 := by ring
  have hnBr : 4 * (2 * R + 1) ^ 4 * r ≤ 2500 * x ^ 34 := by
    calc 4 * (2 * R + 1) ^ 4 * r ≤ (2500 * x ^ 24) * x ^ 10 := by gcongr
      _ = 2500 * x ^ 34 := by ring
  have hA1 : 4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1) ≤ (2501 * C + 2) * x ^ 34 := by
    have : 4 * (2 * R + 1) ^ 4 * C * r = C * (4 * (2 * R + 1) ^ 4 * r) := by ring
    rw [this]
    have h1 : C * (4 * (2 * R + 1) ^ 4 * r) ≤ C * (2500 * x ^ 34) := by gcongr
    nlinarith
  have hA0 : 0 ≤ 4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1) := by positivity
  have hA3 : (4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 3 ≤ (2501 * C + 2) ^ 3 * x ^ 102 := by
    calc _ ≤ ((2501 * C + 2) * x ^ 34) ^ 3 := pow_le_pow_left₀ hA0 hA1 3
      _ = _ := by ring
  have hA4 : (4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 4 ≤ (2501 * C + 2) ^ 4 * x ^ 136 := by
    calc _ ≤ ((2501 * C + 2) * x ^ 34) ^ 4 := pow_le_pow_left₀ hA0 hA1 4
      _ = _ := by ring
  have hB1 : 4 * (2 * R + 1) ^ 4 * r + 1 ≤ 2501 * x ^ 34 := by linarith
  have hE1 : Real.exp (-(c * (Lc - 1 - (2 * b * R + 2 * b)))) ≤ E :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_E hx0 hε)
  have hE2 : Real.exp (-(ν * R)) ≤ E :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_E hx0 hε)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hin : C * Sp * Real.exp (-(c * (Lc - 1 - (2 * b * R + 2 * b)))) + C * w ≤
      (C * Sp + C * W) * E := by
    calc _ ≤ C * Sp * E + C * (W * E) := by gcongr
      _ = _ := by ring
  have hin0 : 0 ≤ C * Sp * Real.exp (-(c * (Lc - 1 - (2 * b * R + 2 * b)))) + C * w := by
    positivity
  calc _ ≤ CG * ((2501 * C + 2) ^ 3 * x ^ 102) * ((2501 * x ^ 34) * ((C * Sp + C * W) * E)) +
        CG * ((2501 * C + 2) ^ 4 * x ^ 136) * E := by
        gcongr
    _ = _ := by ring

/-- The term `|Q(ϱB) - Q(B)|`. -/
theorem K5_le {κ α β' s QNC AQ : ℝ} (hx : 10 ≤ x) (hε : 0 ≤ ε₁) (hβ' : Real.exp x / 2 ≤ β')
    (hαβ : β' ≤ α) (hακ : α ≤ β' + 2 * κ) (hκ : 0 ≤ κ) (hsinv : s⁻¹ = Real.sqrt α)
    (hQ0 : 0 ≤ QNC) (hQ : QNC ≤ AQ) :
    (((Real.sqrt β')⁻¹ * s⁻¹) ^ 4 - 1) * QNC * (1 + x ^ 9) ^ 4 ≤
      (8 * κ + 16 * κ ^ 2) * AQ * 16 * x ^ 36 * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := by
  set E := Real.exp ((-(1 / 2 : ℝ) + ε₁) * x)
  have hx0 : 0 ≤ x := by linarith
  have hβ'0 : 0 < β' := lt_of_lt_of_le (by positivity) hβ'
  have hα0 : 0 < α := hβ'0.trans_le hαβ
  set t := α / β' with ht
  have hsq : (Real.sqrt β')⁻¹ * s⁻¹ = Real.sqrt t := by
    rw [hsinv, ht, Real.sqrt_div' α hβ'0.le, div_eq_inv_mul]
  have ht0 : 0 ≤ t := by positivity
  have hρ : ((Real.sqrt β')⁻¹ * s⁻¹) ^ 4 = t ^ 2 := by
    rw [hsq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0]
  rw [hρ]
  have ht1 : 1 ≤ t := (one_le_div hβ'0).2 hαβ
  have hinv : 1 / β' ≤ 2 * Real.exp (-x) := by
    refine (one_div_le_one_div_of_le (by positivity) hβ').trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp0 : 0 < Real.exp (-x) := Real.exp_pos _
  have htu : t - 1 ≤ 4 * κ * Real.exp (-x) := by
    have : t - 1 ≤ 2 * κ * (1 / β') := by
      rw [ht, div_sub_one hβ'0.ne']
      rw [show 2 * κ * (1 / β') = 2 * κ / β' by ring]
      exact div_le_div_of_nonneg_right (by linarith) hβ'0.le
    nlinarith
  have ht2 : t ^ 2 - 1 ≤ (8 * κ + 16 * κ ^ 2) * E := by
    have h1 : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
    have h2 : t + 1 ≤ 2 + 4 * κ := by nlinarith
    have h3 : (t - 1) * (t + 1) ≤ 4 * κ * Real.exp (-x) * (2 + 4 * κ) := by
      have : 0 ≤ t - 1 := by linarith
      calc (t - 1) * (t + 1) ≤ 4 * κ * Real.exp (-x) * (t + 1) := by gcongr
        _ ≤ 4 * κ * Real.exp (-x) * (2 + 4 * κ) := by gcongr
    have h4 := exp_neg_le_E hx0 hε
    have h5 : 4 * κ * Real.exp (-x) * (2 + 4 * κ) = (8 * κ + 16 * κ ^ 2) * Real.exp (-x) := by ring
    rw [h1]
    calc _ ≤ _ := h3
      _ = _ := h5
      _ ≤ _ := by gcongr
  have hx9 : (1 + x ^ 9) ^ 4 ≤ 16 * x ^ 36 := by
    have : 1 ≤ x ^ 9 := one_le_pow₀ (by linarith)
    calc (1 + x ^ 9) ^ 4 ≤ (2 * x ^ 9) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 16 * x ^ 36 := by ring
  have ht20 : 0 ≤ t ^ 2 - 1 := by nlinarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hAQ : 0 ≤ AQ := hQ0.trans hQ
  calc (t ^ 2 - 1) * QNC * (1 + x ^ 9) ^ 4 ≤ ((8 * κ + 16 * κ ^ 2) * E) * AQ * (16 * x ^ 36) :=
        mul_le_mul (mul_le_mul ht2 hQ hQ0 (by positivity)) hx9 (by positivity) (by positivity)
    _ = _ := by ring

/-- The term with `1 - χ` (Statement 6.9(a)). -/
theorem TJ_le {C₀ α ℓ : ℝ} (hx : 10 ≤ x) (hε : 0 ≤ ε₁) (hC₀ : 0 ≤ C₀) (hα : α ≤ Real.exp x)
    (hℓ : 9 / 10 * x ≤ ℓ) :
    (1 + C₀ * Real.sqrt α) ^ 4 * Real.exp (ℓ ^ (10 : ℝ) - ℓ ^ ((10 : ℝ) + 1)) ≤
      (1 + C₀) ^ 4 * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := sqrt_pow_le hC₀ hα hx0
  have h2 := J_le hx hℓ
  have he : Real.exp (2 * x) * (Real.exp (-x) * Real.exp (-(2 * x))) = Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ ≤ ((1 + C₀) ^ 4 * Real.exp (2 * x)) * (Real.exp (-x) * Real.exp (-(2 * x))) := by
        gcongr
    _ = (1 + C₀) ^ 4 * Real.exp (-x) := by rw [mul_assoc, he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_le_E hx0 hε) (by positivity)

/-- The term with `𝒰ᶜ`. -/
theorem Toff_le {C₀ α β' Qw AQ cB : ℝ} (hx : 10 ≤ x) (hε : 0 ≤ ε₁) (hC₀ : 0 ≤ C₀)
    (hα : α ≤ Real.exp x) (hβ' : β' ≤ Real.exp x) (hQw0 : 0 ≤ Qw) (hQw : Qw ≤ AQ)
    (hcB : 3 * x ≤ cB * x ^ 4) :
    ((1 + C₀ * Real.sqrt α) ^ 4 + Qw * (1 + C₀ * Real.sqrt β') ^ 4) * Real.exp (-(cB * x ^ 4)) ≤
      (1 + C₀) ^ 4 * (1 + AQ) * Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := sqrt_pow_le hC₀ hα hx0
  have h2 := sqrt_pow_le hC₀ hβ' hx0
  have he : Real.exp (2 * x) * Real.exp (-(3 * x)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(cB * x ^ 4)) ≤ Real.exp (-(3 * x)) := Real.exp_le_exp.2 (by linarith)
  have hAQ : 0 ≤ AQ := hQw0.trans hQw
  have hsum : (1 + C₀ * Real.sqrt α) ^ 4 + Qw * (1 + C₀ * Real.sqrt β') ^ 4 ≤
      (1 + C₀) ^ 4 * Real.exp (2 * x) + AQ * ((1 + C₀) ^ 4 * Real.exp (2 * x)) :=
    add_le_add h1 (mul_le_mul hQw h2 (by positivity) (hQw0.trans hQw))
  calc _ ≤ ((1 + C₀) ^ 4 * Real.exp (2 * x) + AQ * ((1 + C₀) ^ 4 * Real.exp (2 * x))) *
        Real.exp (-(3 * x)) := mul_le_mul hsum h3 (Real.exp_pos _).le (by positivity)
    _ = (1 + C₀) ^ 4 * (1 + AQ) * (Real.exp (2 * x) * Real.exp (-(3 * x))) := by ring
    _ = (1 + C₀) ^ 4 * (1 + AQ) * Real.exp (-x) := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_le_E hx0 hε)
        (by have := hQw0.trans hQw; positivity)

end YMFlow.M1.Backstep
