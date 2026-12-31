module

public import Phi44.Proofs.P1.Chi.StopRecursion
public import Phi44.Statements.S8b.MovingStop
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison at a fixed level on two stopped tori

Proposition 8.17 compares the neighborhood coordinates at the same
level, with error measured by the mass difference and the two scheduled
masses. Those arguments tend to zero in the regime of paper line 3006.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Apply the fixed-level modulus to the neighborhood coordinates of
any two stops on one torus. -/
public theorem chi_fixed_level_of (h : FixedLevelFlow.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i : ℕ,
      ∃ ϖ : ℝ → ℝ, Tendsto ϖ (𝓝[≥] 0) (𝓝 0) ∧
        ∀ {c C : ℝ} (M : ℕ) (s s' : Stop D.b D.θ M) (_hi : i ≤ s.n) (_hi' : i ≤ s'.n)
          (U : ChiStopCoordinates D g c C s) (V : ChiStopCoordinates D g c C s'),
          |U.coupling i U.mass - V.coupling i V.mass| +
            |zCoord D.b i (U.stiffness i) (U.remainder i) U.mass -
              zCoord D.b i (V.stiffness i) (V.remainder i) V.mass| ≤
              ϖ (|U.mass - V.mass| + |s.sched i - s'.sched i|) := by
  unfold FixedLevelFlow.Stmt at h
  unfold TunedSetup.Eventually
  filter_upwards with κ
  filter_upwards [h] with b hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hC
  filter_upwards [hC] with W hW
  filter_upwards [hW] with g hG
  intro i
  obtain ⟨ϖ, _, hlim, hmod⟩ := hG i
  refine ⟨ϖ, hlim, fun M s s' hi hi' U V => ?_⟩
  have hh := hmod M s s' hi hi' U.mass V.mass U.isStop V.isStop U.domain U.near_mass V.domain V.near_mass
    U.stiffness U.remainder U.coupling V.stiffness V.remainder V.coupling
    (fun m hm => U.coords m (hm.trans hi)) (fun m hm => V.coords m (hm.trans hi'))
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (by simpa only [add_assoc] using hh)

/-- The scheduled mass at a fixed level tends to zero as the stop level
tends to infinity, uniformly over terminal masses in the stop interval. -/
public theorem chi_stop_sched_tendsto {b : ℕ} (hb : 3 ≤ b) {θ : ℝ} {M : ℕ → ℕ}
    (s : ∀ j, Stop b θ (M j)) (hs : Tendsto (fun j => (s j).n) atTop atTop) (i : ℕ) :
    Tendsto (fun j => (s j).sched i) atTop (𝓝 0) := by
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  let r : ℝ := ((b : ℝ) ^ 2)⁻¹
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb₁ (by decide))
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).comp
    ((tendsto_sub_atTop_nat i).comp hs)).const_mul θ
  rw [mul_zero] at hlim
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun j => (s j).sched_pos _ |>.le) ?_
  filter_upwards [tendsto_atTop.1 hs i] with j hj
  change _ ≤ θ * r ^ ((s j).n - i)
  unfold Stop.sched
  have he : 2 * ((i : ℤ) - (s j).n) = -(2 * (((s j).n - i : ℕ) : ℤ)) := by
    rw [Nat.cast_sub hj]
    ring
  rw [he, zpow_neg, zpow_mul, zpow_natCast]
  rw [zpow_ofNat, inv_pow]
  exact mul_le_mul_of_nonneg_right (s j).upper (by positivity)

end Phi44.Proofs
