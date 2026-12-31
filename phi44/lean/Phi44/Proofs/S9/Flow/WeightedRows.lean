module

public import Phi44.Proofs.S9.Flow.PeriodicScore
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Defs.S7.Admissible
import Phi44.Proofs.S9.Flow.LiftedSums

/-!
# Weighted actions of the reference precision rows

Entrywise convergence with uniform exponential bounds gives convergence
of a fixed precision row as a linear functional on the weighted field
space. This supplies the linear factors of the Wick products in Step 3.
-/

open Filter Set
open scoped ENNReal Matrix Topology

namespace Phi44.Proofs

private theorem reduce_sub (N : ℕ) (x y : Site) :
    refZ4Reduce N (x - y) = refZ4Reduce N x - refZ4Reduce N y := by
  funext k
  exact Int.cast_sub _ _

private theorem reduce_add (N : ℕ) (x y : Site) :
    refZ4Reduce N (x + y) = refZ4Reduce N x + refZ4Reduce N y := by
  funext k
  exact Int.cast_add _ _

private theorem shiftedLift_dist {N : ℕ} [NeZero N] (x y : TorusSite N) :
    siteNorm (torusLift (y - x)) = torusDist x y := by
  rw [torusDist_comm]
  unfold siteNorm torusDist
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [cdist_eq_valMinAbs]
  change ((y i - x i).valMinAbs : ℝ) ^ 2 = ((y i - x i).valMinAbs.natAbs : ℝ) ^ 2
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem evalNorm (z : Site) : ‖lp.evalCLM ℝ (fun _ : Site => ℝ) 1 z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x z‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) x z

/-- A fixed row of a converging sequence of exponentially bounded
matrices has a continuous extension to weighted fields. The extensions
converge in operator norm, and their values on periodic fields agree
with the finite matrix action. -/
public theorem criticalFlow_weightedRows_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {α a C : ℝ} (ha : 0 < a) (haα : a < α)
    (hC : 0 ≤ C) (A : ∀ n, Matrix (TorusSite (N n)) (TorusSite (N n)) ℝ)
    (hA : ∀ n x y, |A n x y| ≤ C * Real.exp (-α * torusDist x y))
    (x : Site) (hlim : ∀ y : Site, ∃ l : ℝ, Tendsto (fun n =>
      A n (refZ4Reduce (N n) x) (refZ4Reduce (N n) y)) atTop (𝓝 l)) :
    let w (z : Site) := Real.exp (-a * siteNorm z)
    ∃ (L : ℕ → (lp (fun _ : Site => ℝ) 1) →L[ℝ] ℝ) (l : (lp (fun _ : Site => ℝ) 1) →L[ℝ] ℝ),
      Tendsto L atTop (𝓝 l) ∧
      ∀ n (z : TorusField (N n)), L n (criticalFlow_periodicField w
        (by
          change Summable (fun i => |Real.exp (-a * siteNorm i)|)
          simpa only [abs_of_pos (Real.exp_pos _), sub_zero] using refZ4_exp_summable ha 0) z) =
        (A n *ᵥ z) (refZ4Reduce (N n) x) := by
  classical
  intro w
  choose v hv using hlim
  let R (n : ℕ) := refZ4Reduce (N n)
  let S (n : ℕ) (y : TorusSite (N n)) := torusLift (y - R n x) + x
  have hRS (n : ℕ) : Function.LeftInverse (R n) (S n) := by
    intro y
    change refZ4Reduce _ (torusLift (y - R n x) + x) = y
    rw [reduce_add]
    have he (z : TorusSite (N n)) : refZ4Reduce _ (torusLift z) = z :=
      funext fun _ => ZMod.coe_valMinAbs _
    rw [he, sub_add_cancel]
  have hSR (z : Site) : ∀ᶠ n in atTop, S n (R n z) = z := by
    filter_upwards [refZ4_eventually_coord (z - x) hN] with n hn
    change torusLift (refZ4Reduce _ z - refZ4Reduce _ x) + x = z
    rw [← reduce_sub, refZ4_torusLift_reduce _ hn, sub_add_cancel]
  let F (n : ℕ) (y : TorusSite (N n)) : (lp (fun _ : Site => ℝ) 1) →L[ℝ] ℝ :=
    (A n (R n x) y / w (S n y)) • lp.evalCLM ℝ (fun _ : Site => ℝ) 1 (S n y)
  let f (z : Site) : (lp (fun _ : Site => ℝ) 1) →L[ℝ] ℝ :=
    (v z / w z) • lp.evalCLM ℝ (fun _ : Site => ℝ) 1 z
  have hF (z : Site) : Tendsto (fun n => F n (R n z)) atTop (𝓝 (f z)) := by
    refine (((hv z).div_const (w z)).smul_const
      (lp.evalCLM ℝ (fun _ : Site => ℝ) 1 z)).congr' ?_
    filter_upwards [hSR z] with n hn
    dsimp only [F, R]
    rw [show S n (refZ4Reduce (N n) z) = z from hn]
  let D (z : Site) := (C * Real.exp (a * siteNorm x)) *
    Real.exp (-(α - a) * siteNorm (z - x))
  have hD : Summable D := (refZ4_exp_summable (sub_pos.mpr haα) x).mul_left _
  have hD0 (z : Site) : 0 ≤ D z :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
  have hFD (n : ℕ) (y : TorusSite (N n)) : ‖F n y‖ ≤ D (S n y) := by
    have hS : S n y - x = torusLift (y - R n x) := add_sub_cancel_right _ _
    have hdist : torusDist (R n x) y = siteNorm (S n y - x) := by rw [hS, shiftedLift_dist]
    have hw : w (S n y) = Real.exp (-a * siteNorm (S n y)) := rfl
    have h0 : 0 < w (S n y) := by rw [hw]; positivity
    calc
      ‖F n y‖ ≤ |A n (R n x) y| / w (S n y) := by
        dsimp only [F]
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h0]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) h0.le) (evalNorm _)
      _ ≤ C * Real.exp (-α * siteNorm (S n y - x)) / w (S n y) := by
        rw [← hdist]
        exact div_le_div_of_nonneg_right (hA _ _ _) h0.le
      _ = C * Real.exp (-α * siteNorm (S n y - x) + a * siteNorm (S n y)) := by
        rw [mul_div_assoc, hw, ← Real.exp_sub]
        congr 2
        ring
      _ ≤ D (S n y) := by
        unfold D
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
        have htriangle := refZ4_siteNorm_add_le (S n y - x) x
        rw [sub_add_cancel] at htriangle
        nlinarith only [mul_le_mul_of_nonneg_left htriangle ha.le]
  refine ⟨fun n => ∑ y, F n y, ∑' z, f z,
    (criticalFlow_sum_over_lifts S R hRS hSR hF hD hD0 (.of_forall hFD)).2, ?_⟩
  intro n z
  rw [sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h0 : w (S n y) ≠ 0 := (Real.exp_pos _).ne'
  change (A n (R n x) y / w (S n y)) * (w (S n y) * z (R n (S n y))) =
    A n (R n x) y * z y
  rw [hRS n y, ← mul_assoc, div_mul_cancel₀ _ h0]

end Phi44.Proofs
