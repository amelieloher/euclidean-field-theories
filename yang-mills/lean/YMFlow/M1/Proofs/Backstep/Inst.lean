module

public import YMFlow.M1.Proofs.Backstep.AsymTerms

/-!
# Backstep, helper: the sum of the terms (Step 7 of the note)

The bound of `core` is at most `K_tot x^{165} e^{(-1/2+ε₁)x} ≤ e^{(-1/2+2ε₁)x}` once
`K_tot x^{165} ≤ e^{ε₁x}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

/-- The constant of the final bound. -/
def Ktot (C₀ Ctp CG C Sp W κ AQ cN : ℝ) : ℝ :=
  (1 + C₀) ^ 4 + max Ctp 0 * 2064 +
    (CG * (2501 * C + 2) ^ 3 * 2501 * (C * Sp + C * W) + CG * (2501 * C + 2) ^ 4) +
    (8 * κ + 16 * κ ^ 2) * AQ * 16 + cN * 2 + (1 + C₀) ^ 4 * (1 + AQ)

theorem inst_real {x ε₁ α β' ℓ R s Lc b κ C₀ Ctp ν CG C c Sp CF AQ QNC Qw cB cN : ℝ}
    (hx : 10 ≤ x) (hε₁ : 0 < ε₁) (hε₁8 : ε₁ ≤ 1 / 8)
    (hα1 : Real.exp x / 2 ≤ α) (hα2 : α ≤ Real.exp x) (hβ1 : Real.exp x / 2 ≤ β')
    (hβ2 : β' ≤ Real.exp x) (hαβ : β' ≤ α) (hακ : α ≤ β' + 2 * κ) (hκ : 0 ≤ κ)
    (hℓ1 : 9 / 10 * x ≤ ℓ) (hℓ2 : ℓ ≤ x) (hR1 : x ^ 6 ≤ R) (hR2 : R ≤ x ^ 6 + 1)
    (hs : s = α ^ (-(1 / 2 : ℝ))) (hsinv : s⁻¹ = Real.sqrt α)
    (hLc : x ≤ c * (Lc - 1 - (2 * b * R + 2 * b))) (hνR : x ≤ ν * x ^ 6 / 2)
    (hcB : 3 * x ≤ cB * x ^ 4) (hC₀ : 0 ≤ C₀) (hCG : 0 ≤ CG) (hC : 0 ≤ C) (hSp : 0 ≤ Sp)
    (hcN : 0 ≤ cN) (hQ0 : 0 ≤ QNC) (hQ : QNC ≤ AQ) (hQw0 : 0 ≤ Qw) (hQw : Qw ≤ AQ)
    (hKt : Ktot C₀ Ctp CG C Sp (2 * max CF 0) κ AQ cN * x ^ 165 ≤ Real.exp (ε₁ * x)) :
    (1 + C₀ * Real.sqrt α) ^ 4 * Real.exp (ℓ ^ (10 : ℝ) - ℓ ^ ((10 : ℝ) + 1)) +
        (max Ctp 0 * ((R * (2 * ℓ ^ (2 * (10 : ℝ) + 7))) ^ (4 + 1) * s +
            (2 * ℓ ^ (2 * (10 : ℝ) + 7)) ^ 4 * Real.exp (-(ν * R / 2))) +
          ((CG * (4 * (2 * R + 1) ^ 4 * C * ℓ ^ (10 : ℝ) + 1 + (C + 1)) ^ 3 *
              ((4 * (2 * R + 1) ^ 4 * ℓ ^ (10 : ℝ) + 1) * (C * Sp *
                Real.exp (-(c * (Lc - 1 - (2 * b * R + 2 * b)))) +
                C * max (CF * α ^ (-(1 / 2 : ℝ) + ε₁)) 0)) +
            CG * (4 * (2 * R + 1) ^ 4 * C * ℓ ^ (10 : ℝ) + 1 + (C + 1)) ^ 4 *
              Real.exp (-(ν * R))) +
            (((Real.sqrt β')⁻¹ * s⁻¹) ^ 4 - 1) * QNC * (1 + x ^ 9) ^ 4)) +
        cN * α ^ (-(1 / 2 : ℝ) + ε₁) +
        ((1 + C₀ * Real.sqrt α) ^ 4 + Qw * (1 + C₀ * Real.sqrt β') ^ 4) *
          Real.exp (-(cB * x ^ 4)) ≤
      Real.exp ((-(1 / 2 : ℝ) + 2 * ε₁) * x) := by
  set E := Real.exp ((-(1 / 2 : ℝ) + ε₁) * x) with hE
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hε0 := hε₁.le
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR1
  have hx6R : x ^ 6 / 2 ≤ R / 2 := by linarith
  have hνR' : x ≤ ν * R / 2 := by
    have hν : 0 < ν := by
      by_contra h; push Not at h
      have : ν * x ^ 6 / 2 ≤ 0 := by
        have : 0 ≤ x ^ 6 := by positivity
        nlinarith
      linarith
    nlinarith
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.rpow_nonneg (by linarith [Real.exp_pos x]) _
  have hsE : s ≤ 2 * E := by
    rw [hs]; exact rpow_le_E hx0 hα1 (by norm_num) (by norm_num) (by linarith)
  have hPz : α ^ (-(1 / 2 : ℝ) + ε₁) ≤ 2 * E :=
    rpow_le_E hx0 hα1 (by linarith) (by linarith) le_rfl
  have hw0 : 0 ≤ max (CF * α ^ (-(1 / 2 : ℝ) + ε₁)) 0 := le_max_right _ _
  have hw : max (CF * α ^ (-(1 / 2 : ℝ) + ε₁)) 0 ≤ (2 * max CF 0) * E := by
    have hp0 : 0 ≤ α ^ (-(1 / 2 : ℝ) + ε₁) := Real.rpow_nonneg (by linarith [Real.exp_pos x]) _
    refine max_le ?_ (by positivity)
    calc CF * α ^ (-(1 / 2 : ℝ) + ε₁) ≤ max CF 0 * α ^ (-(1 / 2 : ℝ) + ε₁) := by
          gcongr; exact le_max_left _ _
      _ ≤ max CF 0 * (2 * E) := by gcongr
      _ = _ := by ring
  have hr : ℓ ^ (10 : ℝ) ≤ x ^ 10 := by
    rw [rpow_ten]; exact pow_le_pow_left₀ hℓ0 hℓ2 10
  have hr0 : 0 ≤ ℓ ^ (10 : ℝ) := Real.rpow_nonneg hℓ0 _
  have t1 := TJ_le hx hε0 hC₀ hα2 hℓ1
  have t2 := K2_le (Ctp := Ctp) hx hε0 hℓ0 hℓ2 hR0 hR2 hs0 hsE hνR'
  have t4 := K4_le (CG := CG) (Sp := Sp) (Lc := Lc) (ν := ν) hx hε0 hCG hC hSp hR0 hR2 hr0 hr hw0 hw hLc
    (by linarith)
  have t5 := K5_le hx hε0 hβ1 hαβ hακ hκ hsinv hQ0 hQ
  have t6 := Toff_le hx hε0 hC₀ hα2 hβ2 hQw0 hQw hcB
  have t3 : cN * α ^ (-(1 / 2 : ℝ) + ε₁) ≤ cN * (2 * E) := by gcongr
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have p136 : x ^ 136 ≤ x ^ 165 := pow_le_pow165 hx1 (by norm_num)
  have p36 : x ^ 36 ≤ x ^ 165 := pow_le_pow165 hx1 (by norm_num)
  have p0 : 1 ≤ x ^ 165 := one_le_pow₀ hx1
  have hAQ : 0 ≤ AQ := hQ0.trans hQ
  have hK4c : 0 ≤ CG * (2501 * C + 2) ^ 3 * 2501 * (C * Sp + C * (2 * max CF 0)) +
      CG * (2501 * C + 2) ^ 4 := by
    have : 0 ≤ max CF 0 := le_max_right _ _
    positivity
  have hfin : Ktot C₀ Ctp CG C Sp (2 * max CF 0) κ AQ cN * x ^ 165 * E ≤
      Real.exp ((-(1 / 2 : ℝ) + 2 * ε₁) * x) := by
    have : Real.exp ((-(1 / 2 : ℝ) + 2 * ε₁) * x) = Real.exp (ε₁ * x) * E := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [this]
    gcongr
  refine le_trans ?_ hfin
  unfold Ktot
  have a1 : (1 + C₀) ^ 4 * E ≤ (1 + C₀) ^ 4 * x ^ 165 * E := by
    calc (1 + C₀) ^ 4 * E = (1 + C₀) ^ 4 * 1 * E := by ring
      _ ≤ _ := by gcongr
  have a4 : (CG * (2501 * C + 2) ^ 3 * 2501 * (C * Sp + C * (2 * max CF 0)) +
      CG * (2501 * C + 2) ^ 4) * x ^ 136 * E ≤
      (CG * (2501 * C + 2) ^ 3 * 2501 * (C * Sp + C * (2 * max CF 0)) +
      CG * (2501 * C + 2) ^ 4) * x ^ 165 * E := by gcongr
  have a5 : (8 * κ + 16 * κ ^ 2) * AQ * 16 * x ^ 36 * E ≤
      (8 * κ + 16 * κ ^ 2) * AQ * 16 * x ^ 165 * E := by gcongr
  have a3 : cN * (2 * E) ≤ cN * 2 * x ^ 165 * E := by
    calc cN * (2 * E) = cN * 2 * 1 * E := by ring
      _ ≤ _ := by gcongr
  have a6 : (1 + C₀) ^ 4 * (1 + AQ) * E ≤ (1 + C₀) ^ 4 * (1 + AQ) * x ^ 165 * E := by
    calc (1 + C₀) ^ 4 * (1 + AQ) * E = (1 + C₀) ^ 4 * (1 + AQ) * 1 * E := by ring
      _ ≤ _ := by gcongr
  linarith only [t1, t2, t3, t4, t5, t6, a1, a3, a4, a5, a6]

/-- The side of `Λ_{m'+1}` (at least `e^{cα}`, Statement 6.4(a)) is large. -/
theorem Lc_bound {x α Lc b cD cF R : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b) (hcD : 0 < cD) (hcF : 0 < cF)
    (hα : Real.exp x / 2 ≤ α) (hLc : Real.exp (cD * α) ≤ Lc) (hR : R ≤ x ^ 6 + 1)
    (h6 : (2 / cD) * (2 + 6 * b + 1 / cF) * x ^ 6 ≤ Real.exp x) :
    x ≤ cF * (Lc - 1 - (2 * b * R + 2 * b)) := by
  have h1 : cD * α + 1 ≤ Lc := (Real.add_one_le_exp _).trans hLc
  have h2 : (2 + 6 * b + 1 / cF) * x ^ 6 ≤ cD * α := by
    have : (2 + 6 * b + 1 / cF) * x ^ 6 = cD / 2 * ((2 / cD) * (2 + 6 * b + 1 / cF) * x ^ 6) := by
      field_simp
    rw [this]
    calc cD / 2 * ((2 / cD) * (2 + 6 * b + 1 / cF) * x ^ 6) ≤ cD / 2 * Real.exp x := by gcongr
      _ = cD * (Real.exp x / 2) := by ring
      _ ≤ cD * α := by gcongr
  have hx6 : x ≤ x ^ 6 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 6 := pow_le_pow_right₀ hx (by norm_num)
  have hx61 : 1 ≤ x ^ 6 := one_le_pow₀ hx
  have h3 : x ^ 6 / cF ≤ Lc - 1 - (2 * b * R + 2 * b) := by
    have : 2 * b * R ≤ 2 * b * (x ^ 6 + 1) := by gcongr
    have e : (2 + 6 * b + 1 / cF) * x ^ 6 = 2 * x ^ 6 + 6 * b * x ^ 6 + x ^ 6 / cF := by ring
    have : 4 * b ≤ 4 * b * x ^ 6 := by nlinarith
    nlinarith
  calc x = cF * (x / cF) := by field_simp
    _ ≤ cF * (x ^ 6 / cF) := by gcongr
    _ ≤ _ := by gcongr

end YMFlow.M1.Backstep
