module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The binary entropy and its quartic term -/

open Set

namespace Phi44.Proofs.GPPS.Block

/-- The entropy cost of a Bernoulli magnetization relative to fair signs. -/
@[expose] public noncomputable def entropy (t : ℝ) : ℝ :=
  ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2

private noncomputable def remainder (t : ℝ) : ℝ :=
  entropy t - t ^ 2 / 2 - t ^ 4 / 12

private theorem remainder_continuous : Continuous remainder := by
  unfold remainder entropy
  have hp := Real.continuous_mul_log.comp (continuous_const.add continuous_id : Continuous
    (fun t : ℝ => 1 + t))
  have hm := Real.continuous_mul_log.comp (continuous_const.sub continuous_id : Continuous
    (fun t : ℝ => 1 - t))
  exact (((hp.add hm).div_const 2).sub ((continuous_id.pow 2).div_const 2)).sub
    ((continuous_id.pow 4).div_const 12)

private theorem remainder_neg (t : ℝ) : remainder (-t) = remainder t := by
  unfold remainder entropy
  rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm ((1 - t) * Real.log (1 - t))]
  ring

private theorem remainder_zero : remainder 0 = 0 := by
  norm_num [remainder, entropy]

private theorem hasDerivAt_remainder {t : ℝ} (ht₁ : -1 < t) (ht₂ : t < 1) :
    HasDerivAt remainder (1 / 2 * Real.log ((1 + t) / (1 - t)) - (t + t ^ 3 / 3)) t := by
  have hp : 1 + t ≠ 0 := by linarith
  have hm : 1 - t ≠ 0 := by linarith
  have h₁ := (hasDerivAt_id t).const_add (1 : ℝ)
  have h₂ := (hasDerivAt_id t).const_sub (1 : ℝ)
  have h := ((((h₁.mul (h₁.log hp)).add (h₂.mul (h₂.log hm))).div_const 2).sub
    ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 4 t).div_const 12)
  apply h.congr_deriv
  simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat]
  rw [Real.log_div hp hm]
  field_simp
  ring

private theorem partial_log_nonneg {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) :
    0 ≤ 1 / 2 * Real.log ((1 + t) / (1 - t)) - (t + t ^ 3 / 3) := by
  have h := Real.sum_range_le_log_div h₀ h₁ 2
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The entropy dominates the sum of its quadratic and quartic terms. -/
public theorem entropy_quartic_le (t : ℝ) (ht : |t| ≤ 1) :
    t ^ 2 / 2 + t ^ 4 / 12 ≤ entropy t := by
  have hm : MonotoneOn remainder (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) remainder_continuous.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_remainder (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_remainder (by linarith [hx.1]) hx.2).deriv]
      exact partial_log_nonneg hx.1.le hx.2
  have h : 0 ≤ remainder |t| := remainder_zero ▸ hm (by norm_num) ⟨abs_nonneg _, ht⟩ (abs_nonneg _)
  have he : remainder |t| = remainder t := by
    rcases le_or_gt 0 t with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg hn, remainder_neg]
  rw [he] at h
  unfold remainder at h
  linarith

/-- On the central half of the magnetization range the remainder is of order six. -/
public theorem entropy_quartic_error (t : ℝ) (ht : |t| ≤ 1 / 2) :
    entropy t - (t ^ 2 / 2 + t ^ 4 / 12) ≤ 2 * |t| ^ 6 := by
  let r := |t|
  have h₀ : 0 ≤ r := abs_nonneg _
  have h₁ : r < 1 := by linarith
  have hderiv (y : ℝ) (hy : y ∈ Icc 0 r) :
      ‖1 / 2 * Real.log ((1 + y) / (1 - y)) - (y + y ^ 3 / 3)‖ ≤ 2 * r ^ 5 := by
    have hy' : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2.trans_lt h₁
    have hb := Real.sum_range_sub_log_div_le hy' 2
    norm_num [Finset.sum_range_succ] at hb
    rw [Real.norm_eq_abs]
    apply hb.trans
    have hsq := pow_le_pow_left₀ hy.1 (hy.2.trans ht) 2
    rw [abs_of_nonneg hy.1, div_le_iff₀ (by linarith : 0 < 1 - y ^ 2)]
    have hp : y ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ hy.1 hy.2 _
    have hq : (1 : ℝ) ≤ 2 * (1 - y ^ 2) := by linarith
    calc
      y ^ 5 ≤ r ^ 5 := hp
      _ ≤ r ^ 5 * (2 * (1 - y ^ 2)) := le_mul_of_one_le_right (by positivity) hq
      _ = _ := by ring
  have hh := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hasDerivAt_remainder (by linarith [hy.1]) (hy.2.trans_lt h₁)).hasDerivWithinAt)
    hderiv (show 0 ∈ Icc 0 r from ⟨le_rfl, h₀⟩) (show r ∈ Icc 0 r from ⟨h₀, le_rfl⟩)
  rw [remainder_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h₀] at hh
  have hh' : remainder r ≤ 2 * r ^ 5 * r := (le_abs_self _).trans hh
  have he : remainder r = remainder t := by
    dsimp only [r]
    rcases le_or_gt 0 t with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg hn, remainder_neg]
  rw [he] at hh'
  unfold remainder at hh'
  linarith only [hh', show 2 * r ^ 5 * r = 2 * |t| ^ 6 by unfold r; ring]

end Phi44.Proofs.GPPS.Block
