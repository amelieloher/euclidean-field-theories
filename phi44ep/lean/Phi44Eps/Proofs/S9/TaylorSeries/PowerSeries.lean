module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# The Taylor series at zero of a function that is analytic on the real line

Paper `paper/phi44eps.tex`, lines 2849–2857 (proof of Lemma 9.5). If `φ` is analytic on `ℝ` and its Taylor coefficients at zero are at most `C (n+1)^k ρ^n` with `ρ < 1`, then the Taylor series has a
radius larger than one, and by the identity theorem on the interval of convergence its sum at `1` is `φ(1)`. The paper uses the identity theorem in a complex disc.
-/

open Filter
open scoped Topology ENNReal NNReal

namespace Phi44Eps.Proofs.TaylorSeries

/-- The sum of a power series is analytic on the interval of convergence. -/
public theorem analyticOnNhd_of_hasSum {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ t, |t| < r → HasSum (fun n => c n * t ^ n) (f t)) : AnalyticOnNhd ℝ f (Metric.ball 0 r) := by
  have hp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal r) := by
    refine ⟨ENNReal.le_of_forall_nnreal_lt fun s hs => ?_, ENNReal.ofReal_pos.mpr hr, fun {y} hy => ?_⟩
    · have hs' : |(s : ℝ)| < r := by
        rw [abs_of_nonneg s.coe_nonneg]
        exact (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hs
      refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
      have ht := (h s hs').summable.tendsto_atTop_zero.norm
      simpa only [norm_mul, norm_pow, norm_zero, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg s.coe_nonneg] using ht
    · have hy' : |y| < r := by
        rwa [Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs] at hy
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using h y hy'
  have h1 := hp.analyticOnNhd
  rwa [Metric.eball_ofReal] at h1

/-- The bound `C (n+1)^k x^n`, `|x| < 1`, is summable. -/
private theorem summable_bound (C : ℝ) (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hx : x < 1) : Summable fun n : ℕ => C * ((n : ℝ) + 1) ^ k * x ^ n := by
  have hx' : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h1 := ((summable_pow_mul_geometric_of_norm_lt_one k hx').add (summable_geometric_of_lt_one h0 hx)).mul_left (2 ^ (k - 1))
  have h2 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * x ^ n := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    have h3 := add_pow_le (Nat.cast_nonneg (α := ℝ) n) zero_le_one k
    rw [one_pow] at h3
    exact (mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 n)).trans_eq (by ring)
  exact (h2.mul_left C).congr fun n => by ring

/-- **The Taylor series at zero of a function that is analytic on `ℝ`** sums to `φ(1)` if the coefficients decrease geometrically from some index on. -/
public theorem hasSum_taylor_one {φ : ℝ → ℝ} (hφ : AnalyticOnNhd ℝ φ Set.univ) {C ρ : ℝ} {k n₀ : ℕ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hb : ∀ n, n₀ ≤ n → |iteratedDeriv n φ 0 / n.factorial| ≤ C * ((n : ℝ) + 1) ^ k * ρ ^ n) :
    HasSum (fun n : ℕ => iteratedDeriv n φ 0 / n.factorial) (φ 1) := by
  set c : ℕ → ℝ := fun n => iteratedDeriv n φ 0 / n.factorial with hc
  obtain ⟨s, hs, hs1⟩ := exists_between hρ
  have hs0 : 0 < s := hρ0.trans_lt hs
  have hr : 1 < s⁻¹ := (one_lt_inv₀ hs0).2 hs1
  have hsum (t : ℝ) (ht : |t| < s⁻¹) : Summable fun n => c n * t ^ n := by
    have h1 : ρ * |t| < 1 := by
      calc ρ * |t| ≤ s * |t| := mul_le_mul_of_nonneg_right hs.le (abs_nonneg t)
        _ < s * s⁻¹ := mul_lt_mul_of_pos_left ht hs0
        _ = 1 := mul_inv_cancel₀ hs0.ne'
    refine Summable.of_norm_bounded_eventually_nat (summable_bound C k (mul_nonneg hρ0 (abs_nonneg t)) h1) ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb n hn) (pow_nonneg (abs_nonneg t) n)
  have hS (t : ℝ) (ht : |t| < s⁻¹) : HasSum (fun n => c n * t ^ n) (∑' n, c n * t ^ n) := (hsum t ht).hasSum
  have hSa := analyticOnNhd_of_hasSum (inv_pos.2 hs0) hS
  have hnear : φ =ᶠ[𝓝 0] fun t => ∑' n, c n * t ^ n := by
    obtain ⟨r, hr⟩ := (hφ 0 (Set.mem_univ 0)).hasFPowerSeriesAt
    filter_upwards [hr.eventually_hasSum] with t ht
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at ht
    exact ht.tsum_eq.symm
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) s⁻¹ := Metric.mem_ball_self (inv_pos.2 hs0)
  have key := (hφ.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq hSa (convex_ball (0 : ℝ) s⁻¹).isPreconnected h0 hnear
  have h1 : |(1 : ℝ)| < s⁻¹ := by rwa [abs_one]
  have h2 := key (show (1 : ℝ) ∈ Metric.ball 0 s⁻¹ by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
  rw [h2]
  simpa only [one_pow, mul_one] using hS 1 h1

end Phi44Eps.Proofs.TaylorSeries
