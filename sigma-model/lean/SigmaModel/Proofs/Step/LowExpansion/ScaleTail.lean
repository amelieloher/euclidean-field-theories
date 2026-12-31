module

public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! Absorption of an exponentially small displacement tail by six powers of the noise scale
(L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

theorem exponential_tail_absorb (X : StepData) {s : ℕ} {J K : ℝ}
    (hX : X.IsLarge s J) (hK : 1 ≤ K) (hJ : 1000*K ≤ J) (hs : 4 ≤ s) :
    K*Real.exp (-K⁻¹*(X.M/1000))*X.b ≤ X.eps^6 := by
  have hKpos := zero_lt_one.trans_le hK
  have hJpos : 0 < J := by linarith
  have hKJ : K ≤ J := by linarith
  have hb := hX.normal.strength
  obtain ⟨hg,hg₁,hg₂,_⟩ := eps_properties X hb
  have hbp := zero_lt_one.trans_le hb
  have hRate := inv_anti₀ (show 0 < 1000*K by positivity) hJ
  have hExp : Real.exp (-K⁻¹*(X.M/1000)) ≤ Real.exp (-(X.M:ℝ)/J) := by
    apply Real.exp_le_exp.mpr
    rw [mul_inv_rev] at hRate
    simp only [div_eq_mul_inv]
    calc
      _ = -(K⁻¹*1000⁻¹*(X.M:ℝ)) := by ring
      _ ≤ -(J⁻¹*(X.M:ℝ)) := neg_le_neg
        (mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg _))
      _ = _ := by ring
  have h : K * Real.exp (-K⁻¹*(X.M/1000))*X.b^4 ≤ 1 := by
    calc
      _ ≤ J*Real.exp (-(X.M:ℝ)/J)*X.b^s := mul_le_mul
        (mul_le_mul hKJ hExp (Real.exp_nonneg _) hJpos.le)
        (pow_le_pow_right₀ hb hs) (by positivity) (by positivity)
      _ = J * X.b^s * Real.exp (-(X.M:ℝ)/J) := by ring
      _ ≤ J * X.big^s * X.b^s * Real.exp (-(X.M:ℝ)/J) := by
        gcongr
        exact le_mul_of_one_le_right hJpos.le (one_le_pow₀ hX.normal.big)
      _ ≤ 1 := hX.tail
  rw [show X.eps^6 = (X.eps^2)^3 by rw [← pow_mul],hg₂,inv_pow,← one_div (X.b^3)]
  apply (le_div_iff₀ (pow_pos hbp 3)).mpr
  calc
    _ = K*Real.exp (-K⁻¹*(X.M/1000))*X.b^4 := by ring
    _ ≤ _ := h

theorem scaled_coefficient_tail (X : StepData) {s : ℕ} {J K : ℝ}
    (hX : X.IsLarge s J) (hK : 1 ≤ K) (hJ : 1000*K ≤ J) (hs : 4 ≤ s) (j : ℕ) :
    X.eps^((j:ℤ)-2) * (K*Real.exp (-K⁻¹*X.M)) ≤ X.eps^6 := by
  obtain ⟨hg,hg₁,_,hb⟩ := eps_properties X hX.normal.strength
  have hE : Real.exp (-K⁻¹*X.M) ≤ Real.exp (-K⁻¹*(X.M/1000)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (show (X.M:ℝ)/1000 ≤ X.M by linarith [Nat.cast_nonneg (α := ℝ) X.M])
      (inv_nonneg.mpr (zero_le_one.trans hK))
    linarith
  calc
    _ ≤ X.eps^(-2:ℤ)*(K*Real.exp (-K⁻¹*(X.M/1000))) :=
      mul_le_mul (zpow_le_zpow_right_of_le_one₀ hg hg₁ (by omega))
        (mul_le_mul_of_nonneg_left hE (zero_le_one.trans hK)) (by positivity) (by positivity)
    _ = K*Real.exp (-K⁻¹*(X.M/1000))*X.b := by rw [hb]; ring
    _ ≤ _ := exponential_tail_absorb X hX hK hJ hs

end SigmaModel.LowExpansionAux
