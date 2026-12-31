module

public import Phi44.Defs.S9.TunedFlow
import Mathlib.Analysis.SpecificLimits.Basic

/-! The fixed-level grid spacing and scheduled mass vanish in the depth limit
used in paper lines 3081–3085. -/

namespace Phi44.Proofs

open Filter
open scoped Topology

private theorem depth_sub_tendsto (m : ℕ) : Tendsto (fun M : ℕ => M - m) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k + m)] with M hM
  omega

/-- At fixed level the coarse torus side tends to infinity as the depth increases. -/
public theorem covariance_levelSide_tendsto {D : TunedSetup} (hb : 2 ≤ D.b) (m : ℕ) :
    Tendsto (fun M => D.levSide M m) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [tendsto_atTop.1 (depth_sub_tendsto m) k] with M hM
  have hh : M - m < D.b ^ (M - m) := Nat.lt_pow_self (by omega)
  exact hM.trans ((hh.le).trans (Nat.le_mul_of_pos_left _ D.Q_pos))

/-- The scheduled mass at a fixed level tends to zero as the torus depth tends to infinity. -/
public theorem covariance_schedAt_tendsto {D : TunedSetup} (hb : 2 ≤ D.b) (m : ℕ) :
    Tendsto (fun M : ℕ => schedAt D.b M D.θ m) atTop (𝓝 0) := by
  have hb₁ : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  have hc : ((D.b : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb₁ (by decide))
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ ((D.b : ℝ) ^ 2)⁻¹) hc).comp (depth_sub_tendsto m)).const_mul D.θ
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop m] with M hm
  change D.θ * (((D.b : ℝ) ^ 2)⁻¹) ^ (M - m) = schedAt D.b M D.θ m
  unfold schedAt
  have he : 2 * ((m : ℤ) - M) = -(2 * ((M - m : ℕ) : ℤ)) := by rw [Nat.cast_sub hm]; ring
  rw [he, zpow_neg, zpow_mul, zpow_natCast]
  rw [zpow_ofNat, inv_pow]

end Phi44.Proofs
