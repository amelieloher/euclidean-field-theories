module

public import SigmaModel.Statements.Exp.Scales

/-!
# Absorbing the comparison error in CentreChords (L1401–L1405)

A sufficiently large base scale absorbs the power of the window size and the
exponential tail, even after rescaling the fine chord by the block side.
-/

public section

namespace SigmaModel.CentreChords

private theorem inv_strength_le_window {X : StepData} {s : ℕ} {J : ℝ}
    (h : X.IsLarge s J) : X.b⁻¹ ≤ 2 * X.u := by
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have hr : 1 ≤ √X.b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h.normal.strength
  have he : X.b⁻¹ ≤ X.eps := by
    apply inv_anti₀ (Real.sqrt_pos.2 hb)
    calc
      √X.b = √X.b * 1 := (mul_one _).symm
      _ ≤ √X.b * √X.b := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
      _ = X.b := Real.mul_self_sqrt hb.le
  exact h.window.1.trans' (he.trans (le_mul_of_one_le_right
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) h.one_le_p))

theorem scale_tail {X : StepData} {m : ℕ} {J K : ℝ}
    (h : X.IsLarge (m + 2) J) (hJ : 1 ≤ J) (hK : 0 < K) (hKJ : K ≤ J) :
    J * X.big ^ m * Real.exp (-(X.M : ℝ) / K) ≤ 2 * X.u := by
  have hX : 1 ≤ X.big := h.normal.big
  have hb : 1 ≤ X.b := h.normal.strength
  have hE : Real.exp (-(X.M : ℝ) / K) ≤ Real.exp (-(X.M : ℝ) / J) := by
    apply Real.exp_le_exp.2
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK hKJ
  have hp := pow_le_pow_right₀ hX (show m ≤ m + 2 by omega)
  have hq := pow_le_pow_right₀ hb (show 1 ≤ m + 2 by omega)
  rw [pow_one] at hq
  calc
    J * X.big ^ m * Real.exp (-(X.M : ℝ) / K) ≤ 1 / X.b := by
      apply (le_div_iff₀ (zero_lt_one.trans_le hb)).2
      calc
        _ = (J * X.big ^ m * X.b) * Real.exp (-(X.M : ℝ) / K) := by ring
        _ ≤ (J * X.big ^ (m + 2) * X.b ^ (m + 2)) *
            Real.exp (-(X.M : ℝ) / J) := by
          gcongr
        _ ≤ 1 := h.tail
    _ = X.b⁻¹ := one_div _
    _ ≤ 2 * X.u := inv_strength_le_window h

theorem scale_error {X : StepData} {m : ℕ} {J K l : ℝ} (h : X.IsLarge (m + 2) J)
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (hKJ : K ≤ J) (_hl : 1 ≤ l) (hsize : 4 * l * K ≤ J) :
    l * (K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))) ≤ X.u := by
  have hb : 0 ≤ X.big := zero_le_one.trans h.normal.big
  have he : 0 ≤ X.eps := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hu := h.ratioU.1.le
  have hP : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hm : X.big ^ m * X.p ≤ X.big ^ (m + 2) := by
    calc
      _ ≤ X.big ^ m * X.big := mul_le_mul_of_nonneg_left hP (pow_nonneg hb _)
      _ = X.big ^ (m + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h.normal.big (by omega)
  have hsmall : J * X.big ^ m * X.u ≤ 2 := by
    calc
      _ ≤ J * X.big ^ m * (2 * (X.eps * X.p)) :=
        mul_le_mul_of_nonneg_left h.window.2 (by positivity)
      _ = 2 * (J * (X.big ^ m * X.p) * X.eps) := by ring
      _ ≤ 2 * (J * X.big ^ (m + 2) * X.eps) := by gcongr
      _ ≤ 2 := by linarith [h.small]
  have htail := scale_tail h hJ (zero_lt_one.trans_le hK) hKJ
  have hcombo : J * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) ≤ 4 * X.u := by
    have hs := mul_le_mul_of_nonneg_right hsmall hu
    rw [mul_add, pow_two]
    linarith only [hs, htail]
  have he' : 0 ≤ X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) := by positivity
  have hs := mul_le_mul_of_nonneg_right hsize he'
  linarith only [hs, hcombo]

end SigmaModel.CentreChords
