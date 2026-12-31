module

public import Phi44.Proofs.S1314.Cubic.PeriodicCutoff

/-!
# Pointwise removal of the window

For each pair of angular variables the regularized summand agrees
with the massless value once all positive precision thresholds have
passed below the three legs.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

/-- At fixed momenta the shrinking cutoff eventually gives the full
summand. A zero precision already gives a zero value. -/
public theorem cubic_periodic_regular_eventually_eq {s : ℕ} [NeZero s] (hs : Odd s)
    {τ umin u ν t : ℝ} (hτ : τ ∈ Icc 0 2) (hu : umin ≤ u)
    (hν : ν ∈ Icc (1 / 2) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (hel : Tendsto e atTop (𝓝 0)) (z : CubicAngularPair) :
    ∀ᶠ n in atTop, cubicPeriodicRegular s τ umin (e n) u ν t z = cubicAngularWeight s τ ν t u z := by
  let a := cubicAngularPrecision s τ ν t z.1
  let b := cubicAngularPrecision s τ ν t z.2
  let c := cubicAngularPrecision s τ ν t (-z.1 - z.2)
  have hn (p : Fin 4 → ℝ) := cubic_angular_precision_nonneg hs hτ hν ht p
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0
  · have hW : cubicAngularWeight s τ ν t u z = 0 := by
      unfold cubicAngularWeight
      change _ * (a⁻¹ * b⁻¹ * c⁻¹ / (u + a + b + c) ^ 2) = 0
      rcases h with ha | hb | hc
      · simp [ha]
      · simp [hb]
      · simp [hc]
    exact Eventually.of_forall fun n => by rw [cubic_periodic_regular_eq (he n) hu hν ht, hW, mul_zero]
  push Not at h
  have ha : 0 < a := lt_of_le_of_ne (hn z.1) h.1.symm
  have hb : 0 < b := lt_of_le_of_ne (hn z.2) h.2.1.symm
  have hc : 0 < c := lt_of_le_of_ne (hn (-z.1 - z.2)) h.2.2.symm
  let d := min a (min b c) / 2
  have hd : 0 < d := div_pos (lt_min ha (lt_min hb hc)) (by norm_num)
  filter_upwards [hel.eventually (gt_mem_nhds hd)] with n hn
  have hn' : 2 * e n ≤ min a (min b c) := by
    change e n < min a (min b c) / 2 at hn
    linarith only [hn]
  have hχ : cubicAngularWindow s τ ν t (e n) z = 1 := by
    change cubicLegCutoff (e n) a * cubicLegCutoff (e n) b * cubicLegCutoff (e n) c = 1
    rw [cubic_leg_cutoff_one (he n) (hn'.trans (min_le_left ..)),
      cubic_leg_cutoff_one (he n) (hn'.trans ((min_le_right ..).trans (min_le_left ..))),
      cubic_leg_cutoff_one (he n) (hn'.trans ((min_le_right ..).trans (min_le_right ..))), one_mul, one_mul]
  rw [cubic_periodic_regular_eq (he n) hu hν ht, hχ, one_mul]

end Phi44.Proofs
