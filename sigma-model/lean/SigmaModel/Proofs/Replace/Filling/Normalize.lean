module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! Lipschitz estimate for radial normalization, used in P2:L1389.
The estimate is also in the proof of Paper 1 L2844–2852. -/

public section

namespace SigmaModel.ReplaceFilling

/-- Radial normalization on vectors whose norms are bounded away from zero. -/
theorem normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {η : ℝ} (hη : 0 < η) (ha : η ≤ ‖a‖) (hb : η ≤ ‖b‖) :
    ‖NormedSpace.normalize a - NormedSpace.normalize b‖ ≤ (2/η) * ‖a-b‖ := by
  have ha' : a ≠ 0 := by intro h; simp [h] at ha; linarith
  have hb' : b ≠ 0 := by intro h; simp [h] at hb; linarith
  let x := NormedSpace.normalize a
  let y := NormedSpace.normalize b
  have hsplit : ‖a‖ • (x-y) = (a-b) + (‖b‖-‖a‖) • y := by
    rw [smul_sub, sub_smul, show ‖a‖ • x = a from NormedSpace.norm_smul_normalize a,
      show ‖b‖ • y = b from NormedSpace.norm_smul_normalize b]
    abel
  have h := norm_add_le (a-b) ((‖b‖-‖a‖) • y)
  rw [← hsplit, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg a), show ‖y‖ = 1 from NormedSpace.norm_normalize hb',
    mul_one] at h
  have hdiff := abs_norm_sub_norm_le b a
  rw [norm_sub_rev] at hdiff
  have h' := mul_le_mul_of_nonneg_right ha (norm_nonneg (x-y))
  change ‖x-y‖ ≤ _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hη).mpr
  linarith

end SigmaModel.ReplaceFilling
