module

public import SigmaModel.Proofs.Spin.ErrorFields.ChartGeometry
public import SigmaModel.Proofs.Spin.Output.KernelBounds

/-! Uniform threshold for the correction and period margin, L3577–L3586. -/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open SpinContraction

theorem correction_threshold (A : ℝ) (hA : 0 ≤ A) (d : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ σ : ℝ, 1 ≤ σ →
      Real.log b ≤ 2*σ → σ ≤ 2*(1+Real.log b) →
      let K := A*spinNoise b^2*σ^d
      K ≤ 1/2 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 12*spinRadius 1 b →
        K ≤ spinNoise b*spinDecay t := by
  let C : ℝ := 12301^10
  obtain ⟨b₀,hb₀,h⟩ := noise_mul_log_pow_small (d+100)
    (ε := (2*(1+A*C))⁻¹) (by dsimp [C]; positivity)
  refine ⟨b₀,hb₀,?_⟩
  intro b hb σ hσ hlog hσ' K
  have hg : 0 < spinNoise b :=
    inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans (hb₀.trans_le hb)))
  have hg₁ : spinNoise b ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hb₀.le.trans hb))
  have hr := radius_le_sigma (hb₀.le.trans hb) hσ hlog
  have hσ10 : 1 ≤ σ^10 := one_le_pow₀ hσ
  have hs := h b σ hb (by linarith) hσ'
  have hsmall : A*C*(spinNoise b*σ^(d+100)) ≤ 1/2 := by
    calc
      _ ≤ A*C*(2*(1+A*C))⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (div_le_iff₀ (by dsimp [C]; positivity)).2
        ring_nf
        linarith
  have hdec (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 12*spinRadius 1 b) :
      K ≤ spinNoise b*spinDecay t / 2 := by
    have ht₁ : 1+t ≤ 12301*σ^10 := by linarith
    have hp : (1+t)^10 ≤ C*σ^100 := by
      refine (pow_le_pow_left₀ (by linarith) ht₁ 10).trans_eq ?_
      rw [mul_pow,← pow_mul]
    unfold spinDecay
    rw [← div_eq_mul_inv,div_div, mul_comm ((1+t)^10)]
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ 2*K*(C*σ^100) := by
        convert mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*K by dsimp [K]; positivity) using 1
        ring
      _ = 2*spinNoise b*(A*C*(spinNoise b*σ^(d+100))) := by
        dsimp [K]
        rw [pow_add]
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsmall hg.le]
  refine ⟨?_,fun t ht ht' => (hdec t ht ht').trans ?_⟩
  · have hh := hdec 0 le_rfl (by positivity)
    simp [spinDecay] at hh
    linarith
  · exact div_le_self (mul_nonneg hg.le (decay_nonneg ht)) (by norm_num)

theorem period_threshold :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ σ : ℝ, 1 ≤ σ →
      Real.log b ≤ 2*σ → σ ≤ 2*(1+Real.log b) →
      24*(spinRadius 1 b : ℝ) ≤ b/2 := by
  obtain ⟨b₀,hb₀,h⟩ := noise_mul_log_pow_small 10
    (ε := (1:ℝ)/49200) (by norm_num)
  refine ⟨b₀,hb₀,?_⟩
  intro b hb σ hσ hlog hσ'
  have hg : 0 < spinNoise b :=
    inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans (hb₀.trans_le hb)))
  have hh := h b σ hb (by linarith) hσ'
  have hs : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have hbs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr (hb₀.le.trans hb)
  have hpos : 0 < Real.sqrt b := zero_lt_one.trans_le hbs
  unfold spinNoise at hh
  rw [inv_mul_eq_div] at hh
  have hh' := (div_le_iff₀ hpos).1 hh
  have hr := radius_le_sigma (hb₀.le.trans hb) hσ hlog
  have hsb : Real.sqrt b ≤ b := by
    nlinarith [Real.sq_sqrt (zero_lt_one.trans (hb₀.trans_le hb)).le]
  linarith

end SigmaModel.SpinErrorFieldsBounds
