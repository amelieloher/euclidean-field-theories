module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fine and coarse spacings for DelSampleJoin

The spacing and its positive powers tend to zero at large depths, so the bridge
and sampling thresholds can be imposed in the order of P2:L4507 and P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Filter
open scoped Topology

theorem spacing_tendsto_zero {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (fun k : ℕ => (L : ℝ)^(-(k : ℤ))) atTop (𝓝 0) := by
  have h : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith : 0 ≤ (L : ℝ)))
      (inv_lt_one_of_one_lt₀ h)

theorem spacing_rpow_tendsto_zero {L : ℕ} (hL : 2 ≤ L) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ => ((L : ℝ)^(-(k : ℤ)))^p) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne', Function.comp_def] using
    ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp
      (spacing_tendsto_zero hL))

end SigmaModel.DelSampleJoin
