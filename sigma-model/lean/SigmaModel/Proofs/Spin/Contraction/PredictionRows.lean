module

public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Prediction row moments for SpinCentredContraction

A quadratic output weight and the first difference estimate give the
fixed-centre velocity bounds at L3439–L3443.
-/

public section

namespace SigmaModel.SpinContraction

private theorem quadratic_le_exp {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 ≤ (2 / r ^ 2) * Real.exp (r * t) := by
  have h := Real.pow_div_factorial_le_exp (r * t) (mul_nonneg hr.le ht) 2
  norm_num [mul_pow] at h
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hr 2)).2 (by nlinarith only [h])

private theorem quadratic_weight {r : ℝ} (hr : 0 < r) {t d : ℝ}
    (hd : 0 ≤ d) :
    Real.exp (-r * d) * (d + t) ^ 2 ≤
      (4 / (r / 2) ^ 2 + 2 * t ^ 2) * Real.exp (-(r / 2) * d) := by
  have hs : (d + t) ^ 2 ≤ 2 * d ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (d - t)]
  have hexp : 1 ≤ Real.exp (r / 2 * d) := Real.one_le_exp (by positivity)
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (quadratic_le_exp (half_pos hr) hd) (by norm_num : 0 ≤ (2 : ℝ)))
    (le_mul_of_one_le_right (show 0 ≤ 2 * t ^ 2 by positivity) hexp)
  have heq : Real.exp (-r * d) * Real.exp (r / 2 * d) = Real.exp (-(r / 2) * d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (-r * d) * (2 * d ^ 2 + 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
    _ ≤ Real.exp (-r * d) *
        (2 * (2 / (r / 2) ^ 2 * Real.exp (r / 2 * d)) + 2 * t ^ 2 * Real.exp (r / 2 * d)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = _ := by rw [← heq]; ring

/-- A quadratic velocity weight costs a fixed second moment of an exponential row. -/
theorem weighted_prediction_row {Y E : Type} [Fintype Y] [AddCommGroup Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Periods Y) (y₀ : Y)
    {r B s : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (k : Y → ℝ) (w : Y → E)
    (hk : ∀ y, |k y| ≤ B * Real.exp (-r * T.dist y₀ y))
    (hw : ∀ y, ‖w y‖ ≤ (T.dist y₀ y + s) ^ 2) :
    ‖∑ y, k y • w y‖ ≤
      (B * (4 / (r / 2) ^ 2 + 2 * s ^ 2)) * DriftHighPrediction.latticeExpSum (r / 2) := by
  have hm := (DriftHighPrediction.dist_exp_mass T (half_pos hr) y₀).2
  rw [tsum_fintype] at hm
  have hB' : 0 ≤ B * (4 / (r / 2) ^ 2 + 2 * s ^ 2) := by positivity
  have hpoint (y : Y) :
      ‖k y • w y‖ ≤
        (B * (4 / (r / 2) ^ 2 + 2 * s ^ 2)) * Real.exp (-(r / 2) * T.dist y₀ y) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ B * Real.exp (-r * T.dist y₀ y) * (T.dist y₀ y + s) ^ 2 :=
        mul_le_mul (hk y) (hw y) (norm_nonneg _) (by positivity)
      _ = B * (Real.exp (-r * T.dist y₀ y) * (T.dist y₀ y + s) ^ 2) := by ring
      _ ≤ B * ((4 / (r / 2) ^ 2 + 2 * s ^ 2) * Real.exp (-(r / 2) * T.dist y₀ y)) :=
        mul_le_mul_of_nonneg_left (quadratic_weight hr (t := s)
          (DriftHighPrediction.dist_nonneg T y₀ y)) hB
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hpoint y).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hm hB'

/-- The short-distance difference estimate of L3439, before the rotation correction. -/
theorem weighted_prediction_difference {X Y E : Type} [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Periods X) (Q : Periods Y) (o x : X) (y₀ : Y)
    {r B L t : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hL : 0 < L) (ht : 0 ≤ t)
    (hd : P.dist o x ≤ L) (k : X → Y → ℝ) (w : Y → E)
    (hk : ∀ y, |k x y - k o y| ≤ B / L * P.dist o x *
      Real.exp (-r * Q.dist y₀ y + t * P.dist o x / L))
    (hw : ∀ y, ‖w y‖ ≤ Q.dist y₀ y ^ 2) :
    ‖(∑ y, k x y • w y) - ∑ y, k o y • w y‖ ≤
      B / L * P.dist o x * Real.exp t *
        (4 / (r / 2) ^ 2) * DriftHighPrediction.latticeExpSum (r / 2) := by
  have hd₀ := DriftHighPrediction.dist_nonneg P o x
  have hk' (y : Y) : |k x y - k o y| ≤
      (B / L * P.dist o x * Real.exp t) * Real.exp (-r * Q.dist y₀ y) := by
    rw [mul_assoc (B / L * P.dist o x), ← Real.exp_add]
    apply (hk y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have htd := (div_le_iff₀ hL).2 (mul_le_mul_of_nonneg_left hd ht)
    linarith only [htd]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  simpa only [add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    using weighted_prediction_row Q y₀ (s := 0) hr
      (show 0 ≤ B / L * P.dist o x * Real.exp t by positivity)
      (fun y => k x y - k o y) w hk' (fun y => by simpa only [add_zero] using hw y)

/-- The long-distance estimate of L3439 follows from the two quadratic row moments. -/
theorem weighted_prediction_difference_far {X Y E : Type} [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Periods X) (Q : Periods Y) (o x : X) (block : X → Y)
    {r B L : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hd : L ≤ P.dist o x)
    (hblock : Q.dist (block o) (block x) ≤ 4 * (1 + P.dist o x / L))
    (k : X → Y → ℝ) (w : Y → E)
    (hk : ∀ u y, |k u y| ≤ B * Real.exp (-r * Q.dist (block u) y))
    (hw : ∀ y, ‖w y‖ ≤ Q.dist (block o) y ^ 2) :
    ‖(∑ y, k x y • w y) - ∑ y, k o y • w y‖ ≤
      B * (3 * (4 / (r / 2) ^ 2) + 128) * DriftHighPrediction.latticeExpSum (r / 2) *
        (P.dist o x ^ 2 / L) := by
  let D := P.dist o x
  let t := D / L
  let C := 4 / (r / 2) ^ 2
  let S := DriftHighPrediction.latticeExpSum (r / 2)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have ht : 1 ≤ t := (le_div_iff₀ hL₀).2 (by simpa [D] using hd)
  have hS := (DriftHighPrediction.latticeExpSum_pos (half_pos hr)).le
  have hw' (y : Y) : ‖w y‖ ≤ (Q.dist (block x) y + 4 * (1 + t)) ^ 2 := by
    refine (hw y).trans (pow_le_pow_left₀ (DriftHighPrediction.dist_nonneg Q _ _) ?_ 2)
    have h := (DriftHighPrediction.dist_triangle Q (block o) (block x) y).trans
      (add_le_add_left hblock _)
    simpa only [t, D, add_comm] using h
  have hx := weighted_prediction_row Q (block x) hr hB (k x) w (hk x) hw'
  have ho := weighted_prediction_row Q (block o) (s := 0) hr hB (k o) w (hk o)
    (fun y => by simpa only [add_zero] using hw y)
  have hfar : t ^ 2 ≤ D ^ 2 / L := by
    dsimp only [t]
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg D) hL₀ (by nlinarith only [hL])
  have hquad : 1 ≤ t ^ 2 := by nlinarith only [ht]
  have hconst : 2 * C + 2 * (4 * (1 + t)) ^ 2 ≤ (3 * C + 128) * t ^ 2 := by
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hC' := mul_le_mul_of_nonneg_left hquad hC
    nlinarith only [hquad, ht, hC', hC, mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ t)]
  refine (norm_sub_le _ _).trans ((add_le_add hx ho).trans ?_)
  change B * (C + 2 * (4 * (1 + t)) ^ 2) * S + B * (C + 2 * (0 : ℝ) ^ 2) * S ≤
    B * (3 * C + 128) * S * (D ^ 2 / L)
  calc
    _ = (B * S) * (2 * C + 2 * (4 * (1 + t)) ^ 2) := by ring
    _ ≤ (B * S) * ((3 * C + 128) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hconst (mul_nonneg hB hS)
    _ ≤ (B * S) * ((3 * C + 128) * (D ^ 2 / L)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfar
        (by dsimp only [C]; positivity)) (mul_nonneg hB hS)
    _ = _ := by ring

end SigmaModel.SpinContraction
