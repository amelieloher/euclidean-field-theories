module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Contract.Columns
public import Phi44.Proofs.S7b.Contract.Envelope
import Mathlib.Tactic.Ring

/-! Summing the fine sites in the contraction at paper lines 1213–1219. -/

open Finset Real

namespace Phi44.Proofs

variable {b n k : ℕ} [NeZero b] [NeZero n]

private theorem contract_growth_smooth {r ϱ c₀ J : ℝ} (hr : 0 < r) (hϱ : 0 ≤ ϱ)
    (hc₀ : ϱ ≤ c₀) (hbr : ϱ ≤ (r / 2) * b) (hJ : 0 ≤ J)
    (z : TorusField (b * n)) (z' : TorusField n)
    (hz : ∀ s, exp |z s| ≤ J * ∑ q, exp (-c₀ * torusDist s (scaleSite b q) / b + |z' q|))
    (u : TorusSite (b * n)) :
    ∑ s, exp (-r * torusDist u s + |z s|) ≤
      (J * coerciveExpMass (r / 2)) *
        ∑ q, exp (-ϱ * torusDist u (scaleSite b q) / b + |z' q|) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he (s : TorusSite (b * n)) (q : TorusSite n) :
      exp (-r * torusDist u s) * exp (-c₀ * torusDist s (scaleSite b q) / b + |z' q|) ≤
        exp (-(r / 2) * torusDist u s) * exp (-ϱ * torusDist u (scaleSite b q) / b + |z' q|) := by
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have ht := coercive_dist_triangle u s (scaleSite b q)
    have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ ϱ / (b : ℝ) by positivity)
    have hd := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hbr) (coercive_dist_nonneg u s)
    have hc := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₀ hb.le)
      (coercive_dist_nonneg s (scaleSite b q))
    simp only [div_mul_eq_mul_div, mul_add] at h hd hc
    simp only [neg_mul, neg_div]
    linarith only [h, hd, hc]
  calc
    _ ≤ ∑ s, exp (-r * torusDist u s) * (J * ∑ q, exp (-c₀ * torusDist s (scaleSite b q) / b + |z' q|)) := by
      apply sum_le_sum
      intro s _
      rw [exp_add]
      exact mul_le_mul_of_nonneg_left (hz s) (exp_nonneg _)
    _ = J * ∑ q, ∑ s, exp (-r * torusDist u s) * exp (-c₀ * torusDist s (scaleSite b q) / b + |z' q|) := by
      simp_rw [mul_left_comm _ J]
      rw [← mul_sum]
      congr 1
      simp_rw [mul_sum]
      exact sum_comm
    _ ≤ J * ∑ q, ∑ s, exp (-(r / 2) * torusDist u s) *
        exp (-ϱ * torusDist u (scaleSite b q) / b + |z' q|) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun s _ => he s q) hJ
    _ = J * ∑ q, (∑ s, exp (-(r / 2) * torusDist u s)) *
        exp (-ϱ * torusDist u (scaleSite b q) / b + |z' q|) := by simp only [sum_mul]
    _ ≤ _ := by
      rw [mul_assoc, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hJ
      exact mul_le_mul_of_nonneg_right (coercive_sum_exp _ (half_pos hr) u)
        (sum_nonneg fun _ _ => exp_nonneg _)

private theorem contract_sum_expand (r : ℝ) (w z : TorusField (b * n))
    (A : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (F : (Fin k → TorusSite (b * n)) → ℝ) (y : Fin k → TorusSite n)
    (hF : ∀ xs, |F xs| ≤ envGrowth r w xs z) :
    |contract (fun _ => A) F y| ≤
      ∑ u, w u * (∑ s, exp (-r * torusDist u s + |z s|)) *
        ∏ i, ∑ x, exp (-r * torusDist u x) * |A x (y i)| := by
  let G (u : TorusSite (b * n)) := ∑ s, exp (-r * torusDist u s + |z s|)
  calc
    _ ≤ ∑ xs : Fin k → TorusSite (b * n), |F xs * ∏ i, A (xs i) (y i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ xs, (envGrowth r w xs z) * ∏ i, |A (xs i) (y i)| := by
      simp only [abs_mul, abs_prod]
      exact sum_le_sum fun xs _ => mul_le_mul_of_nonneg_right (hF xs)
        (prod_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ xs : Fin k → TorusSite (b * n), ∑ u, (w u * G u) *
        ∏ i, (exp (-r * torusDist u (xs i)) * |A (xs i) (y i)|) := by
      apply sum_congr rfl
      intro xs _
      rw [envGrowth, sum_mul]
      apply sum_congr rfl
      intro u _
      rw [prod_mul_distrib, ← exp_sum, ← mul_sum]
      change _ * _ * G u * _ = _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [← mul_sum, Fintype.prod_sum]

private theorem smoothed_product (r ϱ : ℝ) (u : TorusSite (b * n))
    (A : Matrix (TorusSite (b * n)) (TorusSite n) ℝ) (y : Fin k → TorusSite n) :
    (∏ i, ∑ x, exp (-r * torusDist u x) * |A x (y i)|) =
      exp (-(4 * ϱ) * (∑ i, torusDist u (scaleSite b (y i))) / b) *
        ∏ i, contractSmoothed r ϱ (y i) (fun x => A x (y i)) u := by
  unfold contractSmoothed
  simp only [prod_mul_distrib, ← exp_sum, ← mul_assoc, ← exp_add]
  have h : -(4 * ϱ) * (∑ i, torusDist u (scaleSite b (y i))) / (b : ℝ) +
      (∑ i, 4 * ϱ * torusDist u (scaleSite b (y i)) / (b : ℝ)) = 0 := by
    rw [← sum_div, ← mul_sum, neg_mul, neg_div, neg_add_cancel]
  rw [h, exp_zero, one_mul]

/-- Summing the fine sites and extracting a uniform coarse decay factor. -/
public theorem contract_sum_bound {r ϱ c₀ η J : ℝ} (hr : 0 < r) (hϱ : 0 ≤ ϱ)
    (hc₀ : ϱ ≤ c₀) (hbr : ϱ ≤ (r / 2) * b) (hJ : 0 ≤ J)
    (hη : 0 ≤ η) (hcost : 2 * η * ((k : ℝ) + 2) ≤ 4 * ϱ) (hgrowth : 2 * η ≤ ϱ)
    (w z : TorusField (b * n)) (z' : TorusField n) (hw : ∀ u, 0 ≤ w u)
    (hz : ∀ s, exp |z s| ≤ J * ∑ q, exp (-c₀ * torusDist s (scaleSite b q) / b + |z' q|))
    (A : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (F : (Fin k → TorusSite (b * n)) → ℝ) (y : Fin k → TorusSite n) (a : Fin k)
    (hF : ∀ xs, |F xs| ≤ envGrowth r w xs z) :
    |contract (fun _ => A) F y| ≤ (J * coerciveExpMass (r / 2)) * (contractDecay η y a z' *
      ∑ u, w u * ∏ i, contractSmoothed r ϱ (y i) (fun x => A x (y i)) u) := by
  let B (u : TorusSite (b * n)) := ∏ i, contractSmoothed r ϱ (y i) (fun x => A x (y i)) u
  let e (u : TorusSite (b * n)) := exp (-(4 * ϱ) * (∑ i, torusDist u (scaleSite b (y i))) / b)
  let Z (u : TorusSite (b * n)) := ∑ q : TorusSite n, exp (-ϱ * torusDist u (scaleSite b q) / b + |z' q|)
  let L := J * coerciveExpMass (r / 2)
  have hL : 0 ≤ L := mul_nonneg hJ (coerciveExpMass_pos (half_pos hr)).le
  have hB (u) : 0 ≤ B u := prod_nonneg fun _ _ => contractSmoothed_nonneg _ _ _ _ _
  calc
    _ ≤ ∑ u, w u * (∑ s, exp (-r * torusDist u s + |z s|)) * (e u * B u) := by
      simpa only [smoothed_product r ϱ, B, e] using contract_sum_expand r w z A F y hF
    _ ≤ ∑ u, w u * (L * Z u) * (e u * B u) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (contract_growth_smooth hr hϱ hc₀ hbr hJ z z' hz u) (hw u))
        (mul_nonneg (exp_nonneg _) (hB u))
    _ = L * ∑ u, (e u * Z u) * (w u * B u) := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by ring
    _ ≤ _ := by
      change L * _ ≤ L * (contractDecay η y a z' * ∑ u, w u * B u)
      apply mul_le_mul_of_nonneg_left _ hL
      rw [mul_sum]
      apply sum_le_sum
      intro u _
      exact mul_le_mul_of_nonneg_right (contract_decay_fine hη hcost hgrowth u y a z')
        (mul_nonneg (hw u) (hB u))

end Phi44.Proofs
