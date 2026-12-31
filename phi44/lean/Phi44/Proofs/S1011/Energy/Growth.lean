module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Growth brackets for localized contractions of the Wick quartic. -/

open Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The factor left by summing the unused legs of a localized tensor. -/
@[expose] public noncomputable def tunedEnergyExpMass (r : ℝ) : ℝ :=
  1 + coerciveExpMass r

public theorem tunedEnergyExpMass_pos {r : ℝ} (hr : 0 < r) :
    0 < tunedEnergyExpMass r := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (coerciveExpMass_pos hr).le

private noncomputable def weight (r : ℝ) (x y : TorusSite N) : ℝ :=
  exp (-r * torusDist x y)

omit [NeZero N] in
private theorem weight_nonneg (r : ℝ) (x y : TorusSite N) : 0 ≤ weight r x y := exp_nonneg _

private noncomputable def weightedGrowth (r : ℝ) (x : TorusSite N) (φ : TorusField N) : ℝ :=
  ∑ z, weight r x z * exp |φ z|

private theorem sum_weight_le {r : ℝ} (hr : 0 < r) (x : TorusSite N) :
    ∑ y, weight r x y ≤ tunedEnergyExpMass r := by
  apply (coercive_sum_exp r hr x).trans
  unfold tunedEnergyExpMass
  linarith

private theorem weightedGrowth_nonneg (r : ℝ) (x : TorusSite N) (φ : TorusField N) :
    0 ≤ weightedGrowth r x φ :=
  sum_nonneg fun z _ => mul_nonneg (weight_nonneg r x z) (exp_nonneg _)

private theorem one_le_weightedGrowth (r : ℝ) (x : TorusSite N) (φ : TorusField N) :
    1 ≤ weightedGrowth r x φ := by
  have hh := single_le_sum (f := fun z => weight r x z * exp |φ z|)
    (fun z _ => mul_nonneg (weight_nonneg r x z) (exp_nonneg _)) (mem_univ x)
  exact (by
    simpa only [weight, coercive_dist_self, mul_zero, exp_zero, one_mul] using
      one_le_exp_iff.mpr (abs_nonneg (φ x)) : 1 ≤ weight r x x * exp |φ x|).trans hh

private theorem anchor {k : ℕ} (r : ℝ) (x : TorusSite N) (xs : Fin k → TorusSite N)
    (φ : TorusField N) :
    exp (-r * ∑ j, torusDist x (xs j)) * weightedGrowth r x φ ≤ envGrowth r 1 xs φ := by
  unfold envGrowth
  simpa only [weightedGrowth, weight, ← exp_add, Pi.one_apply, one_mul] using
    single_le_sum (f := fun v => exp (-r * ∑ j, torusDist v (xs j)) * weightedGrowth r v φ)
      (fun v _ => mul_nonneg (exp_nonneg _) (weightedGrowth_nonneg r v φ)) (mem_univ x)

private theorem anchor_one (r : ℝ) (x : TorusSite N) (φ : TorusField N) :
    weightedGrowth r x φ ≤ envGrowth r 1 ![x] φ := by
  simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, coercive_dist_self, mul_zero, exp_zero, one_mul]
    using anchor r x ![x] φ

private theorem anchor_two (r : ℝ) (x y : TorusSite N) (φ : TorusField N) :
    weight r x y * weightedGrowth r x φ ≤ envGrowth r 1 ![x, y] φ := by
  simpa only [weight, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, coercive_dist_self,
    zero_add] using anchor r x ![x, y] φ

public theorem tunedEnergy_decay_le_env {r : ℝ} (x y : TorusSite N) (φ : TorusField N) :
    exp (-r * torusDist x y) ≤ envGrowth r 1 ![x, y] φ :=
  (le_mul_of_one_le_right (weight_nonneg r x y) (one_le_weightedGrowth r x φ)).trans (anchor_two r x y φ)

public theorem tunedEnergy_weighted_field_le_env {r : ℝ} (x : TorusSite N) (φ : TorusField N) :
    (∑ y, exp (-r * torusDist x y) * |φ y|) ≤ envGrowth r 1 ![x] φ := by
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg r x y))).trans
    (anchor_one r x φ)
  linarith only [add_one_le_exp |φ y|]

private theorem abs_pow_le_exp (x : ℝ) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * exp |x| := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (pow_div_factorial_le_exp _ (abs_nonneg x) k)
  simpa only [mul_comm] using h

private theorem abs_cube_product (x y z : ℝ) :
    |x * y * z| ≤ 6 * (exp |x| + exp |y| + exp |z|) := by
  rw [abs_mul, abs_mul]
  let m := max (max |x| |y|) |z|
  have hx : |x| ≤ m := (le_max_left ..).trans (le_max_left ..)
  have hy : |y| ≤ m := (le_max_right ..).trans (le_max_left ..)
  have hz : |z| ≤ m := le_max_right ..
  have hpos : 0 ≤ m := (abs_nonneg x).trans hx
  calc
    _ ≤ m ^ 3 := by
      rw [pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hpos) hz (abs_nonneg _) (mul_nonneg hpos hpos)
    _ ≤ _ := by
      dsimp only [m]
      rcases le_total |x| |y| with hxy | hyx
      · rw [max_eq_right hxy]
        rcases le_total |y| |z| with hyz | hzy
        · rw [max_eq_right hyz]
          have h := abs_pow_le_exp z 3
          norm_num at h
          linarith only [h, exp_nonneg |x|, exp_nonneg |y|]
        · rw [max_eq_left hzy]
          have h := abs_pow_le_exp y 3
          norm_num at h
          linarith only [h, exp_nonneg |x|, exp_nonneg |z|]
      · rw [max_eq_left hyx]
        rcases le_total |x| |z| with hxz | hzx
        · rw [max_eq_right hxz]
          have h := abs_pow_le_exp z 3
          norm_num at h
          linarith only [h, exp_nonneg |x|, exp_nonneg |y|]
        · rw [max_eq_left hzx]
          have h := abs_pow_le_exp x 3
          norm_num at h
          linarith only [h, exp_nonneg |y|, exp_nonneg |z|]

private theorem abs_centered_product {V A : ℝ} (hA : |A| ≤ V) (x y : ℝ) :
    |x * y - A| ≤ (1 + V) * (exp |x| + exp |y|) := by
  have hxy : |x| * |y| ≤ (|x| ^ 2 + |y| ^ 2) / 2 := by
    nlinarith only [sq_nonneg (|x| - |y|)]
  have hx := abs_pow_le_exp x 2
  have hy := abs_pow_le_exp y 2
  norm_num at hx hy
  rw [sq_abs, sq_abs] at hxy
  have hV : 0 ≤ V := (abs_nonneg _).trans hA
  have hE : 1 ≤ exp |x| + exp |y| :=
    (one_le_exp_iff.mpr (abs_nonneg x)).trans (le_add_of_nonneg_right (exp_nonneg _))
  calc
    _ ≤ |x| * |y| + |A| := by simpa only [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le (x * y) (-A)
    _ ≤ _ := by linarith only [hxy, hx, hy, hA, mul_le_mul_of_nonneg_left hE hV]

/-- The force contraction of a quartic profile with three free legs. -/
public theorem tunedEnergy_wickForce_bound {r P V : ℝ} (hr : 0 < r) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (x : TorusSite N) (φ : TorusField N) (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (F : TorusSite N → TorusSite N → TorusSite N → ℝ)
    (hF : ∀ u v z, |F u v z| ≤ P * exp (-r * (torusDist x u + torusDist x v + torusDist x z)))
    (hA : ∀ v z, |A v z| ≤ V) :
    |∑ u, ∑ v, ∑ z, F u v z * (φ u * φ v * φ z - 3 * φ u * A v z)| ≤
      (18 + 3 * V) * P * tunedEnergyExpMass r ^ 2 * envGrowth r 1 ![x] φ := by
  let w := weight r x
  let W := ∑ u, w u
  let Z := weightedGrowth r x φ
  have hW : 0 ≤ W := sum_nonneg fun u _ => weight_nonneg r x u
  have hz (u : TorusSite N) : |φ u| ≤ exp |φ u| := by linarith only [add_one_le_exp |φ u|]
  have hpoly (u v z : TorusSite N) :
      |φ u * φ v * φ z - 3 * φ u * A v z| ≤
        (6 + 3 * V) * exp |φ u| + 6 * exp |φ v| + 6 * exp |φ z| := by
    have hh := abs_sub (φ u * φ v * φ z) (3 * φ u * A v z)
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hh
    have hlinear := mul_le_mul (mul_le_mul_of_nonneg_left (hz u) (by norm_num : (0 : ℝ) ≤ 3))
      (hA v z) (abs_nonneg _) (by positivity)
    have hc := abs_cube_product (φ u) (φ v) (φ z)
    simp only [abs_mul] at hc
    linarith only [hh, hlinear, hc]
  calc
    _ ≤ ∑ u, ∑ v, ∑ z, (P * w u * w v * w z) *
        ((6 + 3 * V) * exp |φ u| + 6 * exp |φ v| + 6 * exp |φ z|) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ =>
          (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)))
      rw [abs_mul]
      apply mul_le_mul _ (hpoly u v z) (abs_nonneg _) (by
        dsimp only [w]; exact mul_nonneg (mul_nonneg (mul_nonneg hP (weight_nonneg ..))
          (weight_nonneg ..)) (weight_nonneg ..))
      simpa only [w, weight, mul_add, exp_add, mul_assoc] using hF u v z
    _ = (18 + 3 * V) * P * W ^ 2 * Z := by
      have h (u v z : TorusSite N) :
          P * w u * w v * w z * ((6 + 3 * V) * exp |φ u| + 6 * exp |φ v| + 6 * exp |φ z|) =
            (P * (6 + 3 * V)) * ((w u * exp |φ u|) * w v * w z) +
            (P * 6) * (w u * (w v * exp |φ v|) * w z) +
            (P * 6) * (w u * w v * (w z * exp |φ z|)) := by ring
      simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
      dsimp only [W, Z, weightedGrowth, w]
      ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (anchor_one r x φ) (weightedGrowth_nonneg ..)
        (mul_nonneg (by positivity) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW (sum_weight_le hr x) _) (by positivity)

/-- The Hessian contraction of a quartic profile with two free legs. -/
public theorem tunedEnergy_wickHessian_bound {r P V : ℝ} (hr : 0 < r) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (x y : TorusSite N) (φ : TorusField N) (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (F : TorusSite N → TorusSite N → ℝ)
    (hF : ∀ u v, |F u v| ≤ P * exp (-r * (torusDist x y + torusDist x u + torusDist x v)))
    (hA : ∀ u v, |A u v| ≤ V) :
    |∑ u, ∑ v, F u v * (φ u * φ v - A u v)| ≤
      (2 * (1 + V)) * P * tunedEnergyExpMass r * envGrowth r 1 ![x, y] φ := by
  let w := weight r x
  let W := ∑ u, w u
  let Z := weightedGrowth r x φ
  calc
    _ ≤ ∑ u, ∑ v, (P * w y * w u * w v) * ((1 + V) * (exp |φ u| + exp |φ v|)) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => ?_))
      rw [abs_mul]
      apply mul_le_mul _ (abs_centered_product (hA u v) (φ u) (φ v)) (abs_nonneg _) (by
        dsimp only [w]; exact mul_nonneg (mul_nonneg (mul_nonneg hP (weight_nonneg ..))
          (weight_nonneg ..)) (weight_nonneg ..))
      simpa only [w, weight, mul_add, exp_add, mul_assoc] using hF u v
    _ = (2 * (1 + V)) * P * W * (w y * Z) := by
      have h (u v : TorusSite N) :
          P * w y * w u * w v * ((1 + V) * (exp |φ u| + exp |φ v|)) =
            (P * w y * (1 + V)) * ((w u * exp |φ u|) * w v) +
            (P * w y * (1 + V)) * (w u * (w v * exp |φ v|)) := by ring
      simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
      dsimp only [W, Z, weightedGrowth, w]
      ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (anchor_two r x y φ)
        (mul_nonneg (weight_nonneg ..) (weightedGrowth_nonneg ..))
        (mul_nonneg (by positivity) (tunedEnergyExpMass_pos hr).le)
      exact mul_le_mul_of_nonneg_left (sum_weight_le hr x) (by positivity)

end Phi44.Proofs
