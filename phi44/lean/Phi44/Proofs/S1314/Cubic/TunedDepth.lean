module

public import Phi44.Defs.S9.TunedFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Depth thresholds at a fixed level

The torus side tends to infinity, the scheduled mass tends to zero,
and the finite-depth error tends to zero as the depth increases.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- At fixed level a single depth threshold enforces the four
large-torus conditions used in the cubic integral. -/
public theorem cubic_tuned_depth (D : TunedSetup) (hb : 3 ≤ D.b) (j N₀ : ℕ)
    (R : ℝ) {t₀ d₀ : ℝ} (ht₀ : 0 < t₀) (hd₀ : 0 < d₀) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      N₀ ≤ D.levSide M j ∧ schedAt D.b M D.θ j ≤ t₀ ∧ R ≤ D.ell M ∧ (1 / 2 : ℝ) ^ (M - j) ≤ d₀ := by
  have hb₁ : 1 < D.b := by omega
  have hbR : (1 : ℝ) < D.b := by exact_mod_cast hb₁
  have hn : Tendsto (fun M => D.levSide M j) atTop atTop :=
    (tendsto_atTop_mono (fun n => show D.b ^ (n - j) ≤ D.levSide n j from
      by change _ ≤ D.Q * _; exact Nat.le_mul_of_pos_left _ D.Q_pos)
      ((tendsto_pow_atTop_atTop_of_one_lt hb₁).comp (tendsto_sub_atTop_nat j)))
  have he : Tendsto D.ell atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hbR
  have hτ : Tendsto (fun M => D.θ * (((D.b : ℝ) ^ 2)⁻¹) ^ (M - j)) atTop (𝓝 0) := by
    have hh : Tendsto (fun M : ℕ => (((D.b : ℝ) ^ 2)⁻¹) ^ (M - j)) atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ ((D.b : ℝ) ^ 2)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hbR (by norm_num)))).comp (tendsto_sub_atTop_nat j)
    simpa only [mul_zero] using hh.const_mul D.θ
  have hδ := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_sub_atTop_nat j)
  apply eventually_atTop.mp
  filter_upwards [hn.eventually (eventually_ge_atTop N₀), he.eventually (eventually_ge_atTop R),
    hτ.eventually (gt_mem_nhds ht₀), hδ.eventually (gt_mem_nhds hd₀), eventually_ge_atTop j] with M hN hR ht hd hj
  refine ⟨hN, ?_, hR, hd.le⟩
  have hi : (j : ℤ) - M = -(↑(M - j) : ℤ) := by omega
  rw [schedAt, hi, mul_neg, zpow_neg, zpow_mul, zpow_natCast, ← inv_pow]
  exact le_of_lt ht

end Phi44.Proofs
