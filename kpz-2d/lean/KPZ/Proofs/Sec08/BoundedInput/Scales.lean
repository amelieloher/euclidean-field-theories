module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Scale relations for `t = r^(5/4)` and `h = r^(3/4)`
(the proof of Lemma 8.11, Step 3). -/

namespace KPZ.BoundedInputProof

public theorem bootstrap_scales {r : ℝ} (hr : 1 ≤ r) :
    let t := r ^ (5 / 4 : ℝ)
    let h := r ^ (3 / 4 : ℝ)
    1 ≤ t ∧ 1 ≤ h ∧ h = r ^ 2 / t ∧ Real.log (t + 1) ≤ 3 * h := by
  dsimp only
  have hr0 := zero_lt_one.trans_le hr
  let t := r ^ (5 / 4 : ℝ)
  let h := r ^ (3 / 4 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hr (by norm_num)
  have hh : 1 ≤ h := Real.one_le_rpow hr (by norm_num)
  have ht0 := zero_lt_one.trans_le ht
  have hh0 := zero_lt_one.trans_le hh
  have he : h = r ^ 2 / t := by
    apply (eq_div_iff ht0.ne').2
    change r ^ (3 / 4 : ℝ) * r ^ (5 / 4 : ℝ) = r ^ 2
    rw [← Real.rpow_add hr0, show (3 / 4 : ℝ) + 5 / 4 = 2 by norm_num, Real.rpow_two]
  refine ⟨ht, hh, he, ?_⟩
  have hl := Real.log_le_log (show 0 < t + 1 by positivity) (show t + 1 ≤ 2 * t by linarith)
  rw [Real.log_mul (by norm_num) ht0.ne'] at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlo := Real.log_le_sub_one_of_pos hh0
  have htlog : Real.log t = (5 / 3) * Real.log h := by
    dsimp only [t, h]
    rw [Real.log_rpow hr0, Real.log_rpow hr0]
    ring
  change Real.log (t + 1) ≤ 3 * h
  linarith only [hl, hlog2, hlo, htlog, hh]

end KPZ.BoundedInputProof
