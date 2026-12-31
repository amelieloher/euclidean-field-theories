module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Contract.Growth
import Mathlib.Tactic.Ring

/-! Extracting the coarse envelope at paper lines 1217–1219 and 1223. -/

open Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n k : ℕ} [NeZero n]

/-- The factor extracted from the fine exponential kernels, summed over the site carrying growth. -/
@[expose] public noncomputable def contractDecay (η : ℝ) (y : Fin k → TorusSite n)
    (a : Fin k) (z : TorusField n) : ℝ :=
  ∑ q, exp (-η * ((∑ i, torusDist (y a) (y i)) + torusDist (y a) q) + |z q|)

public theorem contractDecay_nonneg (η : ℝ) (y : Fin k → TorusSite n)
    (a : Fin k) (z : TorusField n) : 0 ≤ contractDecay η y a z :=
  sum_nonneg fun _ _ => exp_nonneg _

/-- A version of the distance extraction at line 1219, using the graph-distance comparison. -/
public theorem contract_decay_fine [NeZero b] {ϱ η : ℝ} (hη : 0 ≤ η)
    (hcost : 2 * η * ((k : ℝ) + 2) ≤ 4 * ϱ) (hgrowth : 2 * η ≤ ϱ)
    (u : TorusSite (b * n)) (y : Fin k → TorusSite n) (a : Fin k) (z : TorusField n) :
    exp (-(4 * ϱ) * (∑ i, torusDist u (scaleSite b (y i))) / b) *
      (∑ q : TorusSite n, exp (-ϱ * torusDist u (scaleSite b q) / b + |z q|)) ≤
      contractDecay η y a z := by
  let d (q : TorusSite n) := torusDist u (scaleSite b q) / (b : ℝ)
  let D := ∑ i, d (y i)
  let S := ∑ i, torusDist (y a) (y i)
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hd (q) : 0 ≤ d q := div_nonneg (coercive_dist_nonneg _ _) hb.le
  have ha : d (y a) ≤ D := single_le_sum (fun i _ => hd (y i)) (mem_univ a)
  have hpoint (q : TorusSite n) : torusDist (y a) q ≤ 2 * (d (y a) + d q) := by
    have ht := coercive_dist_triangle (scaleSite b (y a)) u (scaleSite b q)
    rw [coercive_dist_comm (scaleSite b (y a)) u] at ht
    have hh := (contract_scaled_dist_le (b := b) (y a) q).trans
      (mul_le_mul_of_nonneg_left ht (by norm_num))
    have hh' := (le_div_iff₀ hb).mpr (by simpa only [mul_comm (b : ℝ)] using hh)
    simpa only [d, ← add_div, mul_div_assoc] using hh'
  have hS : S ≤ 2 * ((k : ℝ) * d (y a) + D) := by
    calc
      _ ≤ ∑ i, 2 * (d (y a) + d (y i)) := sum_le_sum fun i _ => hpoint (y i)
      _ = _ := by simp [← mul_sum, sum_add_distrib, D]
  have hD : 0 ≤ D := sum_nonneg fun i _ => hd (y i)
  have hS' : S ≤ 2 * (((k : ℝ) + 1) * D) := by
    have hh := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith only [hS, hh]
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hsum : (∑ i, torusDist u (scaleSite b (y i))) / (b : ℝ) = D := sum_div _ _ _
  rw [mul_div_assoc, hsum, mul_div_assoc]
  change -(4 * ϱ) * D + (-ϱ * d q + |z q|) ≤ -η * (S + torusDist (y a) q) + |z q|
  have h1 := mul_le_mul_of_nonneg_left hS' hη
  have h2 := mul_le_mul_of_nonneg_left (hpoint q) hη
  have h3 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * η by positivity)
  have h4 := mul_le_mul_of_nonneg_right hcost hD
  have h5 := mul_le_mul_of_nonneg_right hgrowth (hd q)
  linarith only [h1, h2, h3, h4, h5]

private theorem envelope_at_point {η ϱ r : ℝ} (hr : 0 ≤ r)
    (hη : 4 * r * ((k : ℝ) + 2) ≤ η) (hϱ : 4 * r * ((k : ℝ) + 1) ≤ ϱ)
    (y : Fin k → TorusSite n) (a j : Fin k) (p q : TorusSite n) :
    4 * r * ((∑ i, torusDist p (y i)) + torusDist p q) ≤
      ϱ * torusDist p (y j) + η * ((∑ i, torusDist (y a) (y i)) + torusDist (y a) q) := by
  let S := ∑ i, torusDist (y a) (y i)
  let d := torusDist p (y j)
  let e := torusDist (y a) q
  have hS : 0 ≤ S := sum_nonneg fun _ _ => coercive_dist_nonneg _ _
  have hj : torusDist (y a) (y j) ≤ S :=
    single_le_sum (f := fun i => torusDist (y a) (y i)) (fun _ _ => coercive_dist_nonneg _ _)
      (mem_univ j)
  have hpoint (x : TorusSite n) : torusDist p x ≤ d + S + torusDist (y a) x := by
    have h := coercive_dist_triangle (y j) (y a) x
    rw [coercive_dist_comm (y j) (y a)] at h
    linarith only [coercive_dist_triangle p (y j) x, h, hj]
  have hsum : ∑ i, torusDist p (y i) ≤ (k : ℝ) * (d + S) + S := by
    calc
      _ ≤ ∑ i, (d + S + torusDist (y a) (y i)) := sum_le_sum fun i _ => hpoint _
      _ = _ := by simp [sum_add_distrib, S, mul_add]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hsum (hpoint q)) (show 0 ≤ 4 * r by positivity)
  have h2 := mul_le_mul_of_nonneg_right hϱ (coercive_dist_nonneg p (y j))
  have h3 := mul_le_mul_of_nonneg_right hη hS
  have hη' : 4 * r ≤ η := by
    have hh := mul_nonneg (show 0 ≤ 4 * r by positivity) (show 0 ≤ (k : ℝ) + 1 by positivity)
    linarith only [hh, hη]
  have h4 := mul_le_mul_of_nonneg_right hη' (coercive_dist_nonneg (y a) q)
  change _ ≤ ϱ * d + η * (S + e)
  change 4 * r * (_ + _) ≤ 4 * r * (_ + (d + S + e)) at h1
  change _ ≤ ϱ * d at h2
  change _ ≤ η * e at h4
  linarith only [h1, h2, h3, h4]

/-- The final triangle-inequality step of line 1223, for a one-site weight envelope. -/
public theorem contract_decay_env {η ϱ r : ℝ} (hr : 0 ≤ r)
    (hη : 4 * r * ((k : ℝ) + 2) ≤ η) (hϱ : 4 * r * ((k : ℝ) + 1) ≤ ϱ)
    (w z : TorusField n) (hw : ∀ p, 0 ≤ w p) (y : Fin k → TorusSite n) (a j : Fin k) :
    contractDecay η y a z * env ϱ w ![y j] ≤ envGrowth (4 * r) w y z := by
  simp only [contractDecay, env, envGrowth, Fin.sum_univ_one, Matrix.cons_val_zero]
  rw [mul_comm, sum_mul]
  apply sum_le_sum
  intro p _
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro q _
  simp only [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hw p)
  linarith only [envelope_at_point hr hη hϱ y a j p q]

/-- The square-root estimate used in line 1223. -/
public theorem contract_sqrt_env (ϱ : ℝ) (w : TorusField n)
    (hw : ∀ p, 0 ≤ w p) (y : TorusSite n) :
    √(env (2 * ϱ) w ![y]) ≤ env ϱ (fun x => √(w x)) ![y] := by
  simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero]
  have ht (x : TorusSite n) :
      (√(w x) * exp (-ϱ * torusDist x y)) ^ 2 = w x * exp (-(2 * ϱ) * torusDist x y) := by
    rw [mul_pow, sq_sqrt (hw x), pow_two, ← exp_add]
    congr 2
    ring
  simp_rw [← ht]
  exact (sqrt_le_iff).mpr ⟨sum_nonneg fun _ _ => by positivity,
    sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity⟩

end Phi44.Proofs
