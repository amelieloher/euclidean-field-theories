module

public import Phi44Eps.Defs.S17.Constants

/-! Numerical bounds used in the induction, paper lines 7500–7526. -/

public section

namespace Phi44Eps.Proofs.Induction

/-- The window length, the small coupling exponent and the slope. -/
theorem window_numbers {D : ℝ} (hD : 2 ≤ D) {J : JunctionConstants} (hk : 3 ≤ J.k) (hΛ : 4 * D ≤ J.Λ) :
    let H := J.Λ ^ (J.k + 1)
    let δ := J.slope
    let β := D * J.gbar
    4 * J.Λ ≤ H ∧ 0 < δ ∧ δ * H = J.Λ ∧ 0 ≤ β ∧ β * (4 * H) ≤ 1 ∧ β ≤ δ / 2 := by
  dsimp only
  let H := J.Λ ^ (J.k + 1)
  let δ := J.slope
  let β := D * J.gbar
  have hΛ' : 1 ≤ J.Λ := by linarith
  have hΛ₀ : 0 < J.Λ := by linarith
  have hH : 4 * J.Λ ≤ H := by
    have h := Real.rpow_le_rpow_of_exponent_le hΛ' (show (2 : ℝ) ≤ J.k + 1 by linarith)
    rw [Real.rpow_two, pow_two] at h
    have h' : 4 ≤ J.Λ := by linarith
    exact (mul_le_mul_of_nonneg_right h' hΛ₀.le).trans h
  have hH₀ : 0 < H := by linarith
  have hδ : 0 < δ := Real.rpow_pos_of_pos hΛ₀ _
  have heq : δ * H = J.Λ := by
    change J.Λ ^ (-J.k) * J.Λ ^ (J.k + 1) = J.Λ
    rw [← Real.rpow_add hΛ₀, neg_add_cancel_left, Real.rpow_one]
  have hβ : 0 ≤ β := mul_nonneg (by linarith) (Real.rpow_nonneg hΛ₀.le _)
  have hpow : J.gbar * H ≤ J.Λ⁻¹ := by
    change J.Λ ^ (-(J.k ^ 2)) * J.Λ ^ (J.k + 1) ≤ J.Λ⁻¹
    rw [← Real.rpow_add hΛ₀, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hΛ'
    nlinarith [sq_nonneg (J.k - 3)]
  have hsmall : β * (4 * H) ≤ 1 := by
    calc β * (4 * H) = (4 * D) * (J.gbar * H) := by dsimp [β]; ring
      _ ≤ J.Λ * J.Λ⁻¹ := mul_le_mul hΛ hpow (mul_nonneg (Real.rpow_nonneg hΛ₀.le _) hH₀.le) hΛ₀.le
      _ = 1 := mul_inv_cancel₀ hΛ₀.ne'
  have hβδ : β ≤ δ / 2 := by
    apply (le_of_mul_le_mul_right ?_ hH₀)
    rw [div_mul_eq_mul_div, heq]
    linarith only [hsmall, hΛ']
  exact ⟨hH, hδ, heq, hβ, hsmall, hβδ⟩

/-- A growth factor over at most four window units. -/
theorem growth_factor {D β H x : ℝ} (hD : 0 ≤ D) (hβ : 0 ≤ β) (hsmall : β * (4 * H) ≤ 1)
    (hx : 0 < x) (hwindow : x ≤ Real.exp (4 * H)) : D * x ^ β ≤ D * Real.exp 1 := by
  apply mul_le_mul_of_nonneg_left _ hD
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have hlog := (Real.log_le_iff_le_exp hx).2 hwindow
  calc Real.log x * β ≤ (4 * H) * β := mul_le_mul_of_nonneg_right hlog hβ
    _ = β * (4 * H) := mul_comm _ _
    _ ≤ 1 := hsmall

end Phi44Eps.Proofs.Induction
