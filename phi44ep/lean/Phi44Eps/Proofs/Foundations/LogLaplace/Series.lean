module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Power series at zero

The derivatives at zero of the sum of a power series, and the power series of `∑_j log(1 + u_j x)` for a summable sequence `u_j ≥ 0`.
-/

open Finset Filter
open scoped Topology ENNReal NNReal

namespace Phi44Eps.Proofs.LogLaplace

/-- The derivatives at zero of the sum of a power series. -/
public theorem iteratedDeriv_of_hasSum {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ t, |t| < r → HasSum (fun n => c n * t ^ n) (f t)) (n : ℕ) : iteratedDeriv n f 0 = n.factorial * c n := by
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
  have h1 := hp.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at h1
  rw [iteratedDeriv_eq_iteratedFDeriv, h1]

/-- The powers of a summable nonnegative sequence are summable. -/
public theorem summable_pow_succ {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hs : Summable u) (k : ℕ) : Summable fun j => u j ^ (k + 1) := by
  have hg : Summable fun j => (∑' j, u j) ^ k * u j := hs.mul_left _
  have hle (j : ℕ) : u j ^ (k + 1) ≤ (∑' j, u j) ^ k * u j := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu j) (hs.le_tsum j fun i _ => hu i) k) (hu j)
  exact hg.of_nonneg_of_le (fun j => pow_nonneg (hu j) _) hle

/-- The terms of the double series for `∑_j log(1 + u_j x)`. -/
private noncomputable def logTerm (u : ℕ → ℝ) (x : ℝ) (q : ℕ × ℕ) : ℝ := (-1) ^ q.2 * (u q.1 ^ (q.2 + 1)) / (q.2 + 1) * x ^ (q.2 + 1)

private theorem abs_logTerm_le {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hs : Summable u) {x : ℝ} (hx : 0 ≤ x) (q : ℕ × ℕ) :
    |logTerm u x q| ≤ u q.1 * x * ((∑' j, u j) * x) ^ q.2 := by
  have h0 : 0 ≤ u q.1 * x := mul_nonneg (hu _) hx
  have hq : (0 : ℝ) < q.2 + 1 := by positivity
  have h1 : |logTerm u x q| = (u q.1 * x) ^ (q.2 + 1) / (q.2 + 1) := by
    rw [logTerm, abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (pow_nonneg (hu _) _),
      abs_of_nonneg (pow_nonneg hx _), abs_of_pos hq, mul_pow]
    ring
  rw [h1]
  calc
    _ ≤ (u q.1 * x) ^ (q.2 + 1) := div_le_self (pow_nonneg h0 _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ = u q.1 * x * (u q.1 * x) ^ q.2 := pow_succ' _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right (hs.le_tsum _ fun i _ => hu i) hx) _) h0

private theorem summable_logTerm {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hs : Summable u) {x : ℝ} (hx : 0 ≤ x) (hx1 : (∑' j, u j) * x < 1) :
    Summable (logTerm u x) := by
  have hP : 0 ≤ (∑' j, u j) * x := mul_nonneg (tsum_nonneg hu) hx
  have h0 : Summable fun j => u j * x := hs.mul_right x
  have hg : Summable fun q : ℕ × ℕ => u q.1 * x * ((∑' j, u j) * x) ^ q.2 :=
    h0.mul_of_nonneg (summable_geometric_of_lt_one hP hx1) (fun j => mul_nonneg (hu j) hx) fun k => pow_nonneg hP k
  have ha : Summable fun q => |logTerm u x q| := hg.of_nonneg_of_le (fun q => abs_nonneg _) (abs_logTerm_le hu hs hx)
  exact ha.of_abs

/-- `∑_j log(1 + u_j x) = ∑_{k ≥ 0} (-1)^k (∑_j u_j^{k+1}) x^{k+1} / (k+1)` for small `x ≥ 0`. -/
public theorem hasSum_tsum_log {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hs : Summable u) {x : ℝ} (hx : 0 ≤ x) (hx1 : (∑' j, u j) * x < 1) :
    HasSum (fun k : ℕ => (-1) ^ k * (∑' j, u j ^ (k + 1)) / (k + 1) * x ^ (k + 1)) (∑' j, Real.log (1 + u j * x)) := by
  have hP : 0 ≤ (∑' j, u j) * x := mul_nonneg (tsum_nonneg hu) hx
  have hle (j : ℕ) : u j * x ≤ (∑' j, u j) * x := mul_le_mul_of_nonneg_right (hs.le_tsum j fun i _ => hu i) hx
  let f : ℕ × ℕ → ℝ := logTerm u x
  have hf : Summable f := summable_logTerm hu hs hx hx1
  have h1 (j : ℕ) : HasSum (fun k => f (j, k)) (Real.log (1 + u j * x)) := by
    have hj : |-(u j * x)| < 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (hu j) hx)]
      exact (hle j).trans_lt hx1
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one hj).neg
    rw [neg_neg, sub_neg_eq_add] at h
    have he : (fun k : ℕ => f (j, k)) = fun k : ℕ => -((-(u j * x)) ^ (k + 1) / ((k : ℝ) + 1)) := by
      funext k
      simp only [f, logTerm]
      rw [neg_pow (u j * x), pow_succ (-1 : ℝ), mul_pow]
      ring
    rw [he]
    exact h
  have h2 (k : ℕ) : HasSum (fun j => f (j, k)) ((-1) ^ k * (∑' j, u j ^ (k + 1)) / (k + 1) * x ^ (k + 1)) := by
    have h3 := (((summable_pow_succ hu hs k).hasSum.mul_left ((-1 : ℝ) ^ k)).div_const ((k : ℝ) + 1)).mul_right (x ^ (k + 1))
    exact h3
  rw [(hf.hasSum.prod_fiberwise h1).tsum_eq]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hf.hasSum).prod_fiberwise h2

end Phi44Eps.Proofs.LogLaplace
