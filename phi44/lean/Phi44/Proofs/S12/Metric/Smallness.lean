module

public import Phi44.Proofs.S12.Metric.TunedCoordinates
public import Phi44.Proofs.S12.Metric.NativeInduction
import Phi44.Proofs.S12.OneLink.Large

/-!
# Small-coupling thresholds for the induction

The conditional growth estimate fixes a lower bound on the blocking
factor. The other smallness inequalities are imposed only after the
tuned setup and the induction prefactor have been chosen.
-/

open Filter Topology Real

namespace Phi44.Proofs

/-- Bookkeeping for the conditional growth smallness condition. -/
public theorem metric_eventually_conditional_small {c₀ ζ A₀ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ b : ℕ in atTop, A₀ * (b : ℝ) ^ (-ζ) * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ 1 := by
  filter_upwards [oneLink_eventually_small ζ (A₀ * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)))
    1 hζ zero_lt_one] with b hb
  exact le_trans (le_of_eq (by ring)) hb

/-- A fixed linear expression in the bare coupling is eventually
smaller than any positive threshold. -/
public theorem metric_eventually_linear_small (A B : ℝ) (hB : 0 < B) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, A * g ≤ B := by
  have hc : Continuous (fun g : ℝ => A * g) := continuous_const.mul continuous_id
  have hh : Tendsto (fun g : ℝ => A * g) (𝓝[>] 0) (𝓝 (A * 0)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at hh
  exact (hh.eventually (Iio_mem_nhds hB)).mono fun _ hg => hg.le

/-- Assemble the smallness tests uniformly in all fine and initial
couplings, when each is at most twice the bare coupling. -/
public theorem metric_eventually_induction_small
    {S A B D ε L ρ : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ g ≤ 1 ∧ A * √(2 * g) ≤ ε ∧ A * √(2 * g) ≤ 1 ∧
      ρ * g ≤ 32 ∧ ∀ gj ≤ 2 * g,
        B * (S ^ 2 * gj) ≤ S ∧ S ^ 2 * gj ≤ S ∧ 4 * D * gj ≤ 1 ∧ L * gj ≤ 1 / 2 ∧
        S ^ 3 * (L * gj) ≤ 1 := by
  have hg : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin
  filter_upwards [hg, metric_eventually_linear_small 1 1 zero_lt_one,
    oneLink_eventually_small_g A ε hε, oneLink_eventually_small_g A 1 zero_lt_one,
    metric_eventually_linear_small ρ 32 (by norm_num),
    metric_eventually_linear_small (2 * B * S ^ 2) S hS,
    metric_eventually_linear_small (2 * S ^ 2) S hS,
    metric_eventually_linear_small (8 * D) 1 zero_lt_one,
    metric_eventually_linear_small (2 * L) (1 / 2) (by norm_num),
    metric_eventually_linear_small (2 * S ^ 3 * L) 1 zero_lt_one] with
    g hg hg' hε' hε'' hρ hb hs hd hl hs'
  refine ⟨hg, by simpa only [one_mul] using hg', hε', hε'', hρ, fun gj hgj => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hgj (show 0 ≤ B * S ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hgj (sq_nonneg S)
  have h₃ := mul_le_mul_of_nonneg_left hgj (show 0 ≤ 4 * D by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hgj hL
  have h₅ := mul_le_mul_of_nonneg_left hgj (show 0 ≤ S ^ 3 * L by positivity)
  exact ⟨by nlinarith only [h₁, hb], by nlinarith only [h₂, hs], by nlinarith only [h₃, hd],
    by nlinarith only [h₄, hl], by nlinarith only [h₅, hs']⟩

end Phi44.Proofs
