module

public import SigmaModel.Defs.FieldLimit.Samples
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! FieldFDD: the growing-window coupling cost vanishes (L8173–L8174, L8268–L8273). -/

public section

open Filter
open scoped Topology

namespace SigmaModel.FieldFDDProof

private theorem log_ratio_tendsto :
    Tendsto (fun m : ℝ => Real.log (2 * m) / m ^ (1 / 64 : ℝ)) atTop (𝓝 0) := by
  have h₁ := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 64 by norm_num)).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun m : ℝ => Real.log 2 / m ^ (1 / 64 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have h := h₂.add h₁
  rw [add_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun m hm => ?_)
  dsimp only
  rw [Real.log_mul (by norm_num) hm.ne', add_div]

private theorem cost_eq {m : ℝ} (hm : 0 < m) (K : ℝ) (J : ℕ) :
    fieldCouplingCost m (m ^ (1 / 32 : ℝ)) K J =
      K * (Real.sqrt J * (Real.log (2 * m) / m ^ (1 / 64 : ℝ) +
        m ^ (-27 / 32 : ℝ)) + (J : ℝ) ^ (5 / 4 : ℝ) * m ^ (-23 / 64 : ℝ)) := by
  have hs : Real.sqrt (m ^ (1 / 32 : ℝ)) = m ^ (1 / 64 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le]
    norm_num
  have h₁ : (m ^ (1 / 32 : ℝ)) ^ 5 / m = m ^ (-27 / 32 : ℝ) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hm.le]
    calc
      _ = m ^ ((1 / 32 : ℝ) * 5) / m ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
      _ = _ := by rw [← Real.rpow_sub hm]; norm_num
  have h₂ : (m ^ (1 / 32 : ℝ)) ^ (9 / 2 : ℝ) / Real.sqrt m = m ^ (-23 / 64 : ℝ) := by
    rw [← Real.rpow_mul hm.le, Real.sqrt_eq_rpow, ← Real.rpow_sub hm]
    norm_num
  rw [fieldCouplingCost, hs, h₁, mul_div_assoc, h₂]

/-- With fixed profile count and bounds, the L8173 cost vanishes at the largest window. -/
theorem cost_tendsto (C K : ℝ) (J : ℕ) :
    Tendsto (fun m : ℝ => C * fieldCouplingCost m (m ^ (1 / 32 : ℝ)) K J)
      atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m : ℝ => m ^ (-27 / 32 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 27 / 32 by norm_num)
  have h₂ : Tendsto (fun m : ℝ => m ^ (-23 / 64 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 23 / 64 by norm_num)
  have h := ((((log_ratio_tendsto.add h₁).const_mul (Real.sqrt J)).add
      (h₂.const_mul ((J : ℝ) ^ (5 / 4 : ℝ)))).const_mul K).const_mul C
  simp only [add_zero, mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun m hm => ?_)
  exact congrArg (C * ·) (cost_eq hm K J).symm

end SigmaModel.FieldFDDProof
