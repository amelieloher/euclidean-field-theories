module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Dominated convergence of spectral powers below one, used at L7115–L7119. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.RealTimePowerSum

/-- A summable family of nonnegative powers of bases strictly below one has vanishing
power sum as the real exponent tends to infinity. -/
theorem tendsto_zero {ι : Type*} {q : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ i, 0 ≤ q i) (hlt : ∀ i, q i < 1)
    (hs : Summable (fun i => q i ^ a)) :
    Tendsto (fun t : ℝ => ∑' i, q i ^ t) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun (t : ℝ) i => q i ^ t)
    (g := fun _ => (0 : ℝ)) hs
    (fun i => tendsto_rpow_atTop_of_base_lt_one _ (by linarith [hq i]) (hlt i))
    (by
      filter_upwards [eventually_ge_atTop a] with t ht i
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hq i) _)]
      exact Real.rpow_le_rpow_of_exponent_ge' (hq i) (hlt i).le ha ht)
  simpa only [tsum_zero] using h

end SigmaModel.RealTimePowerSum
