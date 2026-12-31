module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S9.CriticalFlow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Constants for the expansion of the mobility (paper lines 4907–4924)

* `κ > 0` in the setup (it is chosen in `𝓝[>] 0`);
* the lag `k` with `b^{-2k} ≤ s₀` and `C b^{-2κk} ≤ ζ` (line 4908);
* smallness of `g` in the form `K g < c`;
* `2I₀ log b/β_* = log(4/3)/(8π²)` (line 4922).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.MobilityExpAux

public theorem tunedEventually_kap_pos : Phi44.TunedSetup.Eventually (fun D => 0 < D.kap) := by
  unfold Phi44.TunedSetup.Eventually
  filter_upwards [self_mem_nhdsWithin] with kap hkap
  refine Filter.Eventually.of_forall fun b hb0 ho => ?_
  refine Filter.Eventually.of_forall fun θ Q hQ hr => ?_
  exact Filter.Eventually.of_forall fun C => Filter.Eventually.of_forall fun K => hkap

/-- Smallness of `g`: `K g < c` for `g` near `0⁺`. -/
public theorem ev_small (K c : ℝ) (hc : 0 < c) : ∀ᶠ g in 𝓝[>] (0 : ℝ), K * g < c := by
  have : Tendsto (fun g : ℝ => K * g) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun g : ℝ => K * g) (𝓝 0) (𝓝 (K * 0)) :=
      ((continuous_const.mul continuous_id).tendsto (0 : ℝ))
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact this.eventually (gt_mem_nhds hc)

/-- The lag (line 4908): `b^{-2k} ≤ s₀` and `C₄ b^{-2κk} C₅ ≤ ζ`. -/
public theorem exists_lag {b κ s₀ ζ C₄ C₅ : ℝ} (hb : 1 < b) (hκ : 0 < κ) (hs₀ : 0 < s₀) (hζ : 0 < ζ) :
    ∃ k : ℕ, 1 ≤ k ∧ ((b ^ k) ^ 2)⁻¹ ≤ s₀ ∧ C₄ * b ^ (-(2 * κ * k)) * C₅ ≤ ζ := by
  have hb0 : 0 < b := by linarith
  have t1 : Tendsto (fun k : ℕ => ((b ^ k) ^ 2)⁻¹) atTop (𝓝 0) := by
    have e : (fun k : ℕ => ((b ^ k) ^ 2)⁻¹) = fun k : ℕ => ((b ^ 2)⁻¹) ^ k := by
      funext k
      rw [← pow_mul, mul_comm, pow_mul, inv_pow]
    rw [e]
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb two_ne_zero)
  have hq : b ^ (-(2 * κ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have hq0 : 0 ≤ b ^ (-(2 * κ)) := Real.rpow_nonneg hb0.le _
  have t2 : Tendsto (fun k : ℕ => C₄ * b ^ (-(2 * κ * k)) * C₅) atTop (𝓝 0) := by
    have e : (fun k : ℕ => C₄ * b ^ (-(2 * κ * k)) * C₅) = fun k : ℕ => C₄ * (b ^ (-(2 * κ))) ^ k * C₅ := by
      funext k
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, neg_mul]
    rw [e]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul C₄).mul_const C₅
  obtain ⟨k, hk⟩ := ((t1.eventually (ge_mem_nhds hs₀)).and
    ((t2.eventually (ge_mem_nhds hζ)).and (eventually_ge_atTop 1))).exists
  exact ⟨k, hk.2.2, hk.1, hk.2.1⟩

/-- `2I₀ log b/β_* = log(4/3)/(8π²)` (line 4922). -/
public theorem cstar_eq (b : ℕ) (hb : 1 < b) :
    Real.log (4 / 3) / (8 * Real.pi ^ 2) = 2 * Phi44.cubicIntegral * Real.log b / Phi44.betaStar b := by
  have hlb : Real.log b ≠ 0 := (Real.log_pos (by exact_mod_cast hb)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Phi44.cubicIntegral Phi44.betaStar
  field_simp
  ring

end Phi44.Proofs.MobilityExpAux
