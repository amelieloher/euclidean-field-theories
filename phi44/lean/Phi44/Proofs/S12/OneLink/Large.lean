module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smallness for large `b` and small `g` (Lemma 12.1, order of the constants)
-/

open Filter Topology

namespace Phi44.Proofs

/-- `C b^{-ζ} ≤ ε` for all large `b`. -/
public theorem oneLink_eventually_small (ζ C ε : ℝ) (hζ : 0 < ζ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, C * (b : ℝ) ^ (-ζ) ≤ ε := by
  have h : Tendsto (fun b : ℕ => C * (b : ℝ) ^ (-ζ)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop hζ).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  exact (h.eventually (Iio_mem_nhds hε)).mono fun _ hb => hb.le

/-- `K √(2g) ≤ ε₀` for all small `g`. -/
public theorem oneLink_eventually_small_g (K ε₀ : ℝ) (hε : 0 < ε₀) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), K * Real.sqrt (2 * g) ≤ ε₀ := by
  have hc : Continuous fun g : ℝ => K * Real.sqrt (2 * g) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have h : Tendsto (fun g : ℝ => K * Real.sqrt (2 * g)) (𝓝[>] (0 : ℝ)) (𝓝 (K * Real.sqrt (2 * 0))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, Real.sqrt_zero, mul_zero] at h
  exact (h.eventually (Iio_mem_nhds hε)).mono fun _ hg => hg.le

end Phi44.Proofs
