module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Normalizing the response gradient increment

The estimate (e.increment) controls the unnormalized gradient difference.
The energy formula and the lower bound on the response coefficient give
the corresponding estimate for the normalized difference at line 4965.
-/

namespace Phi44.Proofs

/-- If the lower-scale gradient has squared norm at most its response
coefficient, normalization preserves the incremental estimate up to the
constant four. -/
public theorem ou_normalized_increment_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v : E) {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a)
    (huv : ‖u - v‖ ^ 2 ≤ a - b) (hv : ‖v‖ ^ 2 ≤ b) :
    ‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 ≤ 4 * (a - b) := by
  let d := a - b
  let A := a⁻¹ * ‖u - v‖
  let B := (d / (a * b)) * ‖v‖
  have ha : 1 ≤ a := hb.trans hab
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hap.le) (norm_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hd (mul_nonneg hap.le hbp.le)) (norm_nonneg _)
  have hA₂ : A ^ 2 ≤ d := by
    have hA' : A ≤ ‖u - v‖ := mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha)
    exact (pow_le_pow_left₀ hA hA' 2).trans huv
  have hD : d ≤ a ^ 2 * b := by
    calc
      d ≤ a := sub_le_self _ hbp.le
      _ ≤ a ^ 2 := by nlinarith only [mul_nonneg hap.le (sub_nonneg.mpr ha)]
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg a) hb
  have hB₂ : B ^ 2 ≤ d := by
    change ((d / (a * b)) * ‖v‖) ^ 2 ≤ d
    rw [mul_pow, div_pow]
    calc
      _ ≤ (d ^ 2 / (a * b) ^ 2) * b := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ d := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < (a * b) ^ 2)).mpr
        have h := mul_le_mul_of_nonneg_left hD (mul_nonneg hd hbp.le)
        nlinarith only [h]
  have hi : b⁻¹ - a⁻¹ = d / (a * b) := by dsimp [d]; field_simp [hap.ne', hbp.ne']
  have he : a⁻¹ • u - b⁻¹ • v =
      a⁻¹ • (u - v) - (d / (a * b)) • v := by
    rw [← hi, smul_sub, sub_smul]
    abel
  have hle : ‖a⁻¹ • u - b⁻¹ • v‖ ≤ A + B := by
    rw [he]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hap.le),
      abs_of_nonneg (div_nonneg hd (mul_nonneg hap.le hbp.le))]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by
    nlinarith only [hA₂, hB₂, sq_nonneg (A - B)])

end Phi44.Proofs
