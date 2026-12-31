module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Absorbing the discrete-to-continuum variance error, paper lines 3411 and 3421. -/

public section

open Filter
open scoped Topology

namespace Phi44.Proofs.W2

private theorem logError_tendsto_zero (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun R : ℝ => (a + Real.log R) * R ^ (1 - s)) atTop (𝓝 0) := by
  have hp : 0 < s - 1 := sub_pos.mpr hs
  have hconst := (tendsto_rpow_neg_atTop hp).const_mul a
  have hlog := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have hlog' : Tendsto (fun R : ℝ => Real.log R * R ^ (-(s - 1))) atTop (𝓝 0) := by
    refine hlog.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => ?_)
    exact (div_eq_mul_inv _ _).trans (congrArg (Real.log R * ·) (Real.rpow_neg hR _).symm)
  rw [mul_zero] at hconst
  have h := hconst.add hlog'
  rw [zero_add] at h
  convert h using 1
  funext R
  rw [neg_sub, ← add_mul]

/-- At sufficiently large scales the variance error is less than half the
spectral excess. The threshold is chosen before the cube and its test family. -/
theorem exists_varianceErrorThreshold {g s c C : ℝ} (hg : 0 < g) (hs : 1 < s)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ R₀ ≥ (1 : ℝ), ∀ R ≥ R₀, C * R ^ (1 - s) ≤ (c / 2) / (g⁻¹ + Real.log R) := by
  have h := (logError_tendsto_zero g⁻¹ hs).eventually_lt_const
    (show 0 < c / (2 * C) by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 h
  refine ⟨max 1 R₀, le_max_left _ _, fun R hR => ?_⟩
  have hR₁ := (le_max_left 1 R₀).trans hR
  have hden : 0 < g⁻¹ + Real.log R := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg hR₁)
  have he := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp
    (hR₀ R ((le_max_right 1 R₀).trans hR))
  apply (le_div_iff₀ hden).2
  linarith only [show (g⁻¹ + Real.log R) * R ^ (1 - s) * (2 * C) =
    2 * (C * R ^ (1 - s) * (g⁻¹ + Real.log R)) by ring, he]

end Phi44.Proofs.W2
