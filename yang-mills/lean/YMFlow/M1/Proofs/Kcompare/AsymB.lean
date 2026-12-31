module

public import YMFlow.M1.Proofs.Kcompare.Asym

/-!
# Kcompare, helper: the final real bookkeeping (Step 4 of the note)

`asym_core`: the bound of `near_integ`, with `E ≲ s(log α)^{54}`, `P₀ ≲ (log α)^{27}`,
`PZ ≲ (log α)^{10}`, the energy constant `≲ s(log α)^{10}`, is at most `C u (log α)^{110}` for
`s = α^{-1/2} ≤ u = α^{-1/2+ε'}`. `ec_le`: the energy constant.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

theorem asym_core {s u ℓ E P₀ PZ EC b0 bp bc M CE e₀ c₀ Cp c₅ Nc : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsu : s ≤ u) (hℓ : 1 ≤ ℓ)
    (hE0 : 0 ≤ E) (hE : E ≤ e₀ * s * ℓ ^ 54) (he₀ : 0 ≤ e₀)
    (hP0 : 0 ≤ P₀) (hP : P₀ ≤ c₀ * ℓ ^ 27) (hc₀ : 0 ≤ c₀)
    (hPZ : PZ = Cp * ℓ ^ 10) (hCp : 0 ≤ Cp)
    (hEC : EC ≤ c₅ * s * ℓ ^ 10) (hc₅ : 0 ≤ c₅)
    (hb0 : b0 ≤ s) (hbp : bp ≤ s) (hbc : bc ≤ Nc) (hbc0 : 0 ≤ bc) (hM : 0 ≤ M) (hCE : 0 ≤ CE) :
    (E + E * (2 * P₀ + E) + E * (P₀ + E) + PZ * E + EC) +
      (1 * b0 + M ^ 2 * u + M * (P₀ + E) * u + PZ * M * u + CE * s ^ 2 * bc) + bp ≤
    (e₀ + e₀ * (2 * c₀ + e₀) + e₀ * (c₀ + e₀) + Cp * e₀ + c₅ + 1 + M ^ 2 + M * (c₀ + e₀) +
      Cp * M + CE * Nc + 1) * u * ℓ ^ 110 := by
  have hl0 : 0 ≤ ℓ := by linarith
  have hk : ∀ k : ℕ, k ≤ 110 → ℓ ^ k ≤ ℓ ^ 110 := fun k hk => pow_le_pow_right₀ hℓ hk
  have hL1 : 1 ≤ ℓ ^ 110 := one_le_pow₀ hℓ
  have hu0 : 0 ≤ u := hs0.trans hsu
  have hsL : s * ℓ ^ 110 ≤ u * ℓ ^ 110 := mul_le_mul_of_nonneg_right hsu (by positivity)
  have h27 : ℓ ^ 27 ≤ ℓ ^ 54 := pow_le_pow_right₀ hℓ (by norm_num)
  have h54 : ℓ ^ 54 ≤ ℓ ^ 110 := hk 54 (by norm_num)
  have hE' : E ≤ e₀ * ℓ ^ 54 := by
    refine hE.trans ?_
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 he₀)
      (by positivity : (0 : ℝ) ≤ ℓ ^ 54)
    rwa [mul_one] at h1
  have hc27 : c₀ * ℓ ^ 27 ≤ c₀ * ℓ ^ 54 := mul_le_mul_of_nonneg_left h27 hc₀
  have hEs0 : 0 ≤ e₀ * s * ℓ ^ 54 := by positivity
  -- E (2P₀ + E)
  have h2P : 2 * P₀ + E ≤ (2 * c₀ + e₀) * ℓ ^ 54 := by linarith
  have hPE : P₀ + E ≤ (c₀ + e₀) * ℓ ^ 54 := by linarith
  have hsq : s * (ℓ ^ 54 * ℓ ^ 54) ≤ s * ℓ ^ 110 := by
    refine mul_le_mul_of_nonneg_left ?_ hs0
    rw [← pow_add]; exact hk _ (by norm_num)
  have t2 : E * (2 * P₀ + E) ≤ e₀ * (2 * c₀ + e₀) * (s * ℓ ^ 110) := by
    calc E * (2 * P₀ + E) ≤ (e₀ * s * ℓ ^ 54) * ((2 * c₀ + e₀) * ℓ ^ 54) :=
          mul_le_mul hE h2P (by linarith) hEs0
      _ = e₀ * (2 * c₀ + e₀) * (s * (ℓ ^ 54 * ℓ ^ 54)) := by ring
      _ ≤ e₀ * (2 * c₀ + e₀) * (s * ℓ ^ 110) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have t3 : E * (P₀ + E) ≤ e₀ * (c₀ + e₀) * (s * ℓ ^ 110) := by
    calc E * (P₀ + E) ≤ (e₀ * s * ℓ ^ 54) * ((c₀ + e₀) * ℓ ^ 54) :=
          mul_le_mul hE hPE (by linarith) hEs0
      _ = e₀ * (c₀ + e₀) * (s * (ℓ ^ 54 * ℓ ^ 54)) := by ring
      _ ≤ e₀ * (c₀ + e₀) * (s * ℓ ^ 110) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have t1 : E ≤ e₀ * (s * ℓ ^ 110) := by
    refine hE.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h54 hs0) he₀
  have t4 : PZ * E ≤ Cp * e₀ * (s * ℓ ^ 110) := by
    rw [hPZ]
    calc Cp * ℓ ^ 10 * E ≤ Cp * ℓ ^ 10 * (e₀ * s * ℓ ^ 54) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = Cp * e₀ * (s * ℓ ^ (10 + 54)) := by ring
      _ ≤ Cp * e₀ * (s * ℓ ^ 110) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk _ (by norm_num)) hs0)
            (by positivity)
  have t5 : EC ≤ c₅ * (s * ℓ ^ 110) := by
    refine hEC.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk _ (by norm_num)) hs0) hc₅
  have hsL1 : s ≤ s * ℓ ^ 110 := le_mul_of_one_le_right hs0 hL1
  have t7 : M ^ 2 * u ≤ M ^ 2 * (u * ℓ ^ 110) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hu0 hL1) (sq_nonneg M)
  have t8 : M * (P₀ + E) * u ≤ M * (c₀ + e₀) * (u * ℓ ^ 110) := by
    have h1 : P₀ + E ≤ (c₀ + e₀) * ℓ ^ 110 :=
      hPE.trans (mul_le_mul_of_nonneg_left h54 (by positivity))
    calc M * (P₀ + E) * u ≤ M * ((c₀ + e₀) * ℓ ^ 110) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM) hu0
      _ = M * (c₀ + e₀) * (u * ℓ ^ 110) := by ring
  have t9 : PZ * M * u ≤ Cp * M * (u * ℓ ^ 110) := by
    rw [hPZ]
    calc Cp * ℓ ^ 10 * M * u = Cp * M * (u * ℓ ^ 10) := by ring
      _ ≤ Cp * M * (u * ℓ ^ 110) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk _ (by norm_num)) hu0)
            (by positivity)
  have t10 : CE * s ^ 2 * bc ≤ CE * Nc * (s * ℓ ^ 110) := by
    have h1 : s ^ 2 * bc ≤ s * Nc := by
      have : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs0 hs1
      calc s ^ 2 * bc ≤ s * bc := mul_le_mul_of_nonneg_right this hbc0
        _ ≤ s * Nc := mul_le_mul_of_nonneg_left hbc hs0
    have hNc : 0 ≤ Nc := hbc0.trans hbc
    calc CE * s ^ 2 * bc = CE * (s ^ 2 * bc) := by ring
      _ ≤ CE * (s * Nc) := mul_le_mul_of_nonneg_left h1 hCE
      _ = CE * Nc * s := by ring
      _ ≤ CE * Nc * (s * ℓ ^ 110) := mul_le_mul_of_nonneg_left hsL1 (by positivity)
  have hNc : 0 ≤ Nc := hbc0.trans hbc
  have hK₁ : 0 ≤ e₀ + e₀ * (2 * c₀ + e₀) + e₀ * (c₀ + e₀) + Cp * e₀ + c₅ + 1 + CE * Nc + 1 := by
    positivity
  have hfin := mul_le_mul_of_nonneg_left hsL hK₁
  linarith [t1, t2, t3, t4, t5, t7, t8, t9, t10, hfin, hb0, hbp, hsL1]

theorem ec_le {α β CEm Cw W fin : ℝ} (hα : 1 ≤ α) (hβ1 : α / 2 ≤ β) (hβ2 : β ≤ α)
    (hℓ : 1 ≤ Real.log α) (hW : max W 0 ≤ α ^ (-(1 / 2 : ℝ))) (hCEm : 0 ≤ CEm) (hCw : 0 ≤ Cw)
    (hfin : 0 ≤ fin) :
    0 ≤ CEm * β⁻¹ + β / α * (2 * max W 0 +
      fin * (α ^ (-(1 / 2 : ℝ)) / β ^ (-(1 / 2 : ℝ)) * Real.log α ^ 10) *
        (Cw * β * (β ^ (-(1 / 2 : ℝ))) ^ 3)) ∧
    CEm * β⁻¹ + β / α * (2 * max W 0 +
      fin * (α ^ (-(1 / 2 : ℝ)) / β ^ (-(1 / 2 : ℝ)) * Real.log α ^ 10) *
        (Cw * β * (β ^ (-(1 / 2 : ℝ))) ^ 3)) ≤
      (2 * CEm + 2 + fin * Cw) * α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 10 := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set s := α ^ (-(1 / 2 : ℝ)) with hs
  set t := β ^ (-(1 / 2 : ℝ)) with ht
  set ρ := Real.log α ^ 10 with hρ
  have hs0 : 0 < s := Real.rpow_pos_of_pos hα0 _
  have ht0 : 0 < t := Real.rpow_pos_of_pos hβ0 _
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hℓ
  have htt : t * t = β⁻¹ := by
    rw [ht, ← Real.rpow_add hβ0]; norm_num; exact Real.rpow_neg_one β
  have hT : fin * (s / t * ρ) * (Cw * β * t ^ 3) = fin * Cw * ρ * s * (β * (t * t)) := by
    field_simp
  rw [htt, mul_inv_cancel₀ hβ0.ne', mul_one] at hT
  rw [hT]
  have hq0 : 0 ≤ β / α := by positivity
  have hq1 : β / α ≤ 1 := (div_le_one hα0).2 hβ2
  have hinv : β⁻¹ ≤ 2 * α⁻¹ := by
    rw [inv_le_comm₀ hβ0 (by positivity), mul_inv, inv_inv]
    linarith
  have hαs : α⁻¹ ≤ s := by
    rw [hs, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hα (by norm_num)
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  have hbr0 : 0 ≤ 2 * max W 0 + fin * Cw * ρ * s := by positivity
  have hbr : 2 * max W 0 + fin * Cw * ρ * s ≤ 2 * s + fin * Cw * ρ * s := by linarith
  constructor
  · have : 0 ≤ CEm * β⁻¹ := by positivity
    have := mul_nonneg hq0 hbr0
    linarith
  · have h1 : CEm * β⁻¹ ≤ 2 * CEm * s := by
      have := mul_le_mul_of_nonneg_left (hinv.trans (by linarith : 2 * α⁻¹ ≤ 2 * s)) hCEm
      linarith
    have h2 : β / α * (2 * max W 0 + fin * Cw * ρ * s) ≤ 2 * s + fin * Cw * ρ * s :=
      (mul_le_of_le_one_left hbr0 hq1).trans hbr
    have h3 : (2 * CEm + 2) * s ≤ (2 * CEm + 2) * s * ρ :=
      le_mul_of_one_le_right (by positivity) hρ1
    nlinarith

theorem near_final {c s u ℓ E P₀ PZ EC b0 bp bc M CE e₀ c₀ Cp c₅ Nc Ct CTp : ℝ}
    (key : |c| ≤ (E + E * (2 * P₀ + E) + E * (P₀ + E) + PZ * E + EC) +
      (1 * b0 + M ^ 2 * u + M * (P₀ + E) * u + PZ * M * u + CE * s ^ 2 * bc) + bp)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsu : s ≤ u) (hℓ : 1 ≤ ℓ)
    (hEd : E = max Ct 0 * s * (2 * ℓ ^ 27) ^ 2) (he₀ : e₀ = max Ct 0 * 4)
    (hPd : P₀ = ℓ ^ 10 + CTp * (2 * ℓ ^ 27)) (hc₀ : c₀ = 1 + CTp * 2) (hCT : 0 ≤ CTp)
    (hPZ : PZ = Cp * ℓ ^ 10) (hCp : 0 ≤ Cp)
    (hEC : EC ≤ c₅ * s * ℓ ^ 10) (hc₅ : 0 ≤ c₅)
    (hb0 : b0 ≤ s) (hbp : bp ≤ s) (hbc : bc ≤ Nc) (hbc0 : 0 ≤ bc) (hM : 0 ≤ M) (hCE : 0 ≤ CE) :
    |c| ≤ (e₀ + e₀ * (2 * c₀ + e₀) + e₀ * (c₀ + e₀) + Cp * e₀ + c₅ + 1 + M ^ 2 + M * (c₀ + e₀) +
      Cp * M + CE * Nc + 1) * u * ℓ ^ 110 := by
  have he₀0 : 0 ≤ e₀ := by rw [he₀]; positivity
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hl0 : 0 ≤ ℓ := by linarith
  have h1027 : ℓ ^ 10 ≤ ℓ ^ 27 := pow_le_pow_right₀ hℓ (by norm_num)
  have hE0 : 0 ≤ E := by rw [hEd]; positivity
  have hE : E ≤ e₀ * s * ℓ ^ 54 := le_of_eq (by rw [hEd, he₀]; ring)
  have hP0 : 0 ≤ P₀ := by rw [hPd]; positivity
  have hP : P₀ ≤ c₀ * ℓ ^ 27 := by
    rw [hPd, hc₀]
    have : (1 + CTp * 2) * ℓ ^ 27 = ℓ ^ 27 + CTp * (2 * ℓ ^ 27) := by ring
    rw [this]; linarith
  exact key.trans (asym_core hs0 hs1 hsu hℓ hE0 hE he₀0 hP0 hP hc₀0 hPZ hCp hEC hc₅ hb0 hbp hbc
    hbc0 hM hCE)

end YMFlow.M1.Kcompare
