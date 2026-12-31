module

public import SigmaModel.Statements.Step.RestoreParts

/-! Absorbing the kinetic and affine changes at the step scales, L2088, L2133–L2135. -/

public section

namespace SigmaModel.ChangeBudget

variable {X : StepData} {m : ℕ} {Q : ℝ}

theorem large_factor (hL : X.IsLarge (m+1) Q) {A : ℝ} (hA : 0 ≤ A) (hAQ : A ≤ Q)
    {j : ℕ} (hj : j ≤ m+1) : A * X.big^j * X.eps ≤ 1 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul hAQ (pow_le_pow_right₀ hL.normal.big hj)
      (pow_nonneg (zero_le_one.trans hL.normal.big) _) (hA.trans hAQ))
    hL.normal.eps_pos.le).trans hL.small

theorem u'_bound (hL : X.IsLarge (m+1) Q) : X.u' ≤ 4 * X.eps * X.big := by
  have hP : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he := hL.normal.eps_pos
  have h := mul_le_mul_of_nonneg_left hP he.le
  linarith [hL.ratioU.2.2, hL.window.2]

theorem u'_le_one (hL : X.IsLarge (m+1) Q) (hQ : 4 ≤ Q) : X.u' ≤ 1 := by
  have h := large_factor hL (by norm_num : (0 : ℝ) ≤ 4) hQ (by omega : 1 ≤ m+1)
  exact (u'_bound hL).trans (by simpa [pow_one, mul_right_comm] using h)

theorem M'_le_big (hL : X.IsLarge (m+1) Q) : (X.M' : ℝ) ≤ X.big := by
  have h : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hL.ratioM.1
  unfold StepData.big
  linarith [hL.one_le_p]

private theorem strength_eps_sq (hN : X.IsNormal) : X.b * X.eps^2 = 1 := by
  rw [StepData.eps, inv_pow, Real.sq_sqrt (zero_le_one.trans hN.strength)]
  exact mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hN.strength))

theorem error_scales (hL : X.IsLarge (m+1) Q) {Cs C K δ : ℝ}
    (hCs : 0 ≤ Cs) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hδ : 0 ≤ δ ∧ δ ≤ (X.b^2)⁻¹) (hQ : 32 * C * (Cs+K) ≤ Q) :
    let E := Cs / (X.g.side : ℝ)^2 * δ + K * X.eps^6 * X.big^m
    0 ≤ E ∧ E ≤ 1 ∧ 32*C*E ≤ 1 ∧ X.b * E ≤ (Cs+K) * X.big^m := by
  let E := Cs / (X.g.side : ℝ)^2 * δ + K * X.eps^6 * X.big^m
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have he := hL.normal.eps_pos
  have hbig : 0 ≤ X.big := zero_le_one.trans hL.normal.big
  have hE0 : 0 ≤ E := by have := hδ.1; dsimp [E]; positivity
  have hdiv : Cs / (X.g.side : ℝ)^2 ≤ Cs := by
    rcases Nat.eq_zero_or_pos X.g.side with h0 | h0
    · simp [h0, hCs]
    · exact div_le_self hCs (one_le_pow₀ (by exact_mod_cast h0))
  have hpow : X.eps^6 ≤ X.eps :=
    pow_le_of_le_one he.le hL.normal.eps_le_one (by norm_num)
  have hs1 : E ≤ (Cs+K) * X.big^m * X.eps := by
    calc E ≤ Cs * X.eps + K * X.eps * X.big^m :=
          add_le_add (mul_le_mul hdiv (hδ.2.trans hL.normal.inv_sq_le) hδ.1 hCs)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (by positivity))
      _ ≤ Cs * X.big^m * X.eps + K * X.eps * X.big^m := by
        gcongr
        exact le_mul_of_one_le_right hCs (one_le_pow₀ hL.normal.big)
      _ = _ := by ring
  have hsmall := large_factor hL (by positivity : 0 ≤ 32*C*(Cs+K)) hQ
    (by omega : m ≤ m+1)
  have hEsmall : 32*C*E ≤ 1 := by
    calc
      _ ≤ (32*C*(Cs+K)) * X.big^m * X.eps := by
        convert mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 32*C) using 1; ring
      _ ≤ _ := hsmall
  have hEle : E ≤ 1 :=
    (le_mul_of_one_le_left hE0 (by linarith : 1 ≤ 32*C)).trans hEsmall
  refine ⟨hE0, hEle, hEsmall, ?_⟩
  have hb := zero_lt_one.trans_le hL.normal.strength
  have hbd : X.b * δ ≤ 1 := by
    calc _ ≤ X.b * (X.b^2)⁻¹ := mul_le_mul_of_nonneg_left hδ.2 hb.le
      _ = X.b⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ hL.normal.strength
  have hbe : X.b * X.eps^6 ≤ 1 := by
    calc _ = (X.b * X.eps^2) * X.eps^4 := by ring
      _ ≤ 1 := by rw [strength_eps_sq hL.normal, one_mul]
                  exact pow_le_one₀ he.le hL.normal.eps_le_one
  calc
    _ = Cs / (X.g.side : ℝ)^2 * (X.b*δ) + K * (X.b*X.eps^6) * X.big^m := by ring
    _ ≤ Cs + K * X.big^m := by
      apply add_le_add
      · exact (mul_le_of_le_one_right (by positivity) hbd).trans hdiv
      · exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (zero_le_one.trans hK) hbe) (by positivity)
    _ ≤ _ := by
      rw [add_mul]
      gcongr
      exact le_mul_of_one_le_right hCs (one_le_pow₀ hL.normal.big)

theorem shift_growth {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (hL : X.IsLarge (m+1) Q)
    (R : Restoration 𝕜 n) {C Cs K E : ℝ}
    (hC : 1 ≤ C) (_hCs : 0 ≤ Cs) (hK : 1 ≤ K)
    (hEb : X.b * E ≤ (Cs+K)*X.big^m)
    (hinc : ‖(X.increment n : 𝕜)‖ ≤ K)
    (hshift : X.u'^2 * ‖R.shift - (X.increment n : 𝕜)‖ ≤ C*E) :
    ‖R.shift‖ ≤ (K + 4*C*(Cs+K))*X.big^m := by
  have h := hL.strength_mul_threshold_sq
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hb := zero_lt_one.trans_le hL.normal.strength
  have hD : ‖R.shift - (X.increment n : 𝕜)‖ ≤ 4*C*(Cs+K)*X.big^m := calc
    _ ≤ (4*X.b*X.u'^2) * ‖R.shift-(X.increment n : 𝕜)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) h
    _ = (4*X.b) * (X.u'^2 * ‖R.shift-(X.increment n : 𝕜)‖) := by ring
    _ ≤ (4*X.b) * (C*E) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = (4*C) * (X.b*E) := by ring
    _ ≤ _ := by convert mul_le_mul_of_nonneg_left hEb (by positivity : 0 ≤ 4*C) using 1; ring
  have hh := norm_add_le (R.shift-(X.increment n : 𝕜)) (X.increment n : 𝕜)
  rw [sub_add_cancel] at hh
  have hK' := le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hL.normal.big (n := m))
  linarith

theorem quarter_ge_eps (hN : X.IsNormal) : X.eps ≤ X.eps ^ (1 / 4 : ℝ) := by
  calc X.eps = X.eps ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hN.eps_pos hN.eps_le_one (by norm_num)

end SigmaModel.ChangeBudget

