module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Scalar large-side thresholds in the CutSupremum argument, P2:L2428–2433. -/

public section

namespace SigmaModel.PredSup

theorem log_side_threshold (D : ℝ) (hD : 0 ≤ D) :
    ∃ L₀ : ℕ, 80 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      D * Real.log (2 * L) / L ≤ 1 / 2 ∧ D * Real.sqrt (Real.log (2 * L)) / L ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((10 * D + 1)^2)
  refine ⟨max 80 N, le_max_left _ _, fun L hL => ?_⟩
  have hL₁ : (1 : ℝ) ≤ L := by
    exact_mod_cast (show 1 ≤ L from (by omega : 1 ≤ max 80 N).trans hL)
  have hLp : (0 : ℝ) < L := by linarith
  have hLn : (N : ℝ) ≤ L := by exact_mod_cast (le_max_right 80 N).trans hL
  have hs : 10 * D + 1 ≤ Real.sqrt (L : ℝ) := by
    apply (Real.le_sqrt (by positivity : 0 ≤ 10 * D + 1) hLp.le).2
    linarith
  have hss := Real.sq_sqrt hLp.le
  have hsp : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hLp
  have hlog : Real.log (2 * L) ≤ 4 * Real.sqrt (L : ℝ) := by
    have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 2 * (L : ℝ) by positivity))
    rw [Real.log_sqrt (by positivity)] at ht
    have ht' : Real.sqrt (2 * (L : ℝ)) ≤ 2 * Real.sqrt (L : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    linarith
  have hlogn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  have hslog : Real.sqrt (Real.log (2 * L)) ≤ 3 * Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hss₁ : 1 ≤ Real.sqrt (L : ℝ) := by
      apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) hLp.le).2
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hss₁) hsp.le]
  constructor
  · apply (div_le_iff₀ hLp).2
    nlinarith [mul_le_mul_of_nonneg_left hlog hD,
      mul_nonneg (sub_nonneg.mpr hs) hsp.le]
  · apply (div_le_iff₀ hLp).2
    nlinarith [mul_le_mul_of_nonneg_left hslog hD,
      mul_nonneg (sub_nonneg.mpr hs) hsp.le]

end SigmaModel.PredSup
