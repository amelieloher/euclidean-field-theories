module

public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted quartic rows

The contraction bounds used for the quartic energy difference in
Lemma 11.7, paper lines 3692 and 3700–3702.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

variable {N : ℕ} [NeZero N]

private noncomputable def fieldSum (r : ℝ) (φ : TorusField N) (x : TorusSite N) : ℝ :=
  ∑ u, Real.exp (-r * torusDist x u + |φ u|)

private theorem fieldSum_nonneg (r : ℝ) (φ : TorusField N) (x : TorusSite N) :
    0 ≤ fieldSum r φ x := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _

private theorem fieldSum_one (r : ℝ) (φ : TorusField N) (x : TorusSite N) :
    1 ≤ fieldSum r φ x := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |φ u|))
    (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ x))
  rw [coercive_dist_self, mul_zero, zero_add]
  exact Real.one_le_exp (abs_nonneg _)

private theorem field_product {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ 27 * (Real.exp a + Real.exp b + Real.exp c) := by
  have h (s : ℝ) : s ≤ 3 * Real.exp (s / 3) := by
    linarith only [Real.add_one_le_exp (s / 3)]
  calc
    _ ≤ (3 * Real.exp (a / 3)) * (3 * Real.exp (b / 3)) * (3 * Real.exp (c / 3)) := by
      gcongr <;> apply h
    _ = 27 * Real.exp ((a + b + c) / 3) := by
      rw [show (a + b + c) / 3 = a / 3 + b / 3 + c / 3 by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      have havg : (a + b + c) / 3 ≤ max a (max b c) := by
        linarith only [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
          (le_max_right b c).trans (le_max_right a (max b c))]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (Real.exp_le_exp.mpr havg).trans ?_
      rcases le_total a (max b c) with ha' | ha'
      · rw [max_eq_right ha']
        rcases le_total b c with hb' | hb'
        · rw [max_eq_right hb']
          linarith only [Real.exp_nonneg a, Real.exp_nonneg b]
        · rw [max_eq_left hb']
          linarith only [Real.exp_nonneg a, Real.exp_nonneg c]
      · rw [max_eq_left ha']
        linarith only [Real.exp_nonneg b, Real.exp_nonneg c]

private theorem weighted_field {r : ℝ} (hr : 0 ≤ r) (φ : TorusField N) (x a : TorusSite N)
    (d : ℝ) (ha : torusDist x a ≤ d) :
    Real.exp (-r * d) * Real.exp |φ a| ≤ fieldSum r φ x := by
  rw [← Real.exp_add]
  refine le_trans ?_ (Finset.single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |φ u|))
    (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ a))
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hr)) le_rfl)

private theorem weighted_row_le (r : ℝ) (F : (Fin 4 → TorusSite N) → ℝ) (x : TorusSite N) :
    (∑ a, ∑ b, ∑ c, Real.exp (r * (torusDist x a + torusDist x b + torusDist x c)) *
      |F ![x,a,b,c]|) ≤ norm4 (4 * r) F := by
  unfold norm4
  refine le_ciSup_of_le (Set.finite_range _).bddAbove x ?_
  simpa only [show ∀ d : ℝ, 4 * r * d / 4 = r * d by intro d; ring] using
    (le_rfl : (∑ a, ∑ b, ∑ c, Real.exp (r * (torusDist x a + torusDist x b + torusDist x c)) *
      |F ![x,a,b,c]|) ≤ _)

private theorem env_at_anchor (r : ℝ) (φ : TorusField N) {k : ℕ}
    (xs : Fin k → TorusSite N) (x : TorusSite N) :
    Real.exp (-r * ∑ j, torusDist x (xs j)) * fieldSum r φ x ≤ envGrowth r 1 xs φ := by
  unfold envGrowth
  simpa only [Pi.one_apply, one_mul, fieldSum] using
    Finset.single_le_sum
      (f := fun u => Real.exp (-r * ∑ j, torusDist u (xs j)) * fieldSum r φ u)
      (fun u _ => mul_nonneg (Real.exp_nonneg _) (fieldSum_nonneg r φ u)) (Finset.mem_univ x)

/-- A quartic row paired with three field values, or with one field
value and one bounded matrix entry. -/
theorem quartic_row_one {r : ℝ} (hr : 0 ≤ r) (F : (Fin 4 → TorusSite N) → ℝ)
    (φ : TorusField N) (x : TorusSite N) (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    {s B : ℝ} (hs₀ : |s| ≤ 1) (hB : 0 ≤ B) (hA : ∀ a b, |A a b| ≤ B) :
    |∑ a, ∑ b, ∑ c, F ![x,a,b,c] * φ a * (s * (φ b * φ c) - A b c)| ≤
      (81 + B) * norm4 (4 * r) F * envGrowth r 1 ![x] φ := by
  have henv := env_at_anchor r φ ![x] x
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, coercive_dist_self, mul_zero, Real.exp_zero,
    one_mul] at henv
  let W := (81 + B) * fieldSum r φ x
  have hW : 0 ≤ W := mul_nonneg (by positivity) (fieldSum_nonneg r φ x)
  have hterm (a b c : TorusSite N) :
      |φ a * (s * (φ b * φ c) - A b c)| ≤
        W * Real.exp (r * (torusDist x a + torusDist x b + torusDist x c)) := by
    let d := torusDist x a + torusDist x b + torusDist x c
    have hwa := weighted_field hr φ x a d (by dsimp [d]; linarith only [coercive_dist_nonneg x a, coercive_dist_nonneg x b, coercive_dist_nonneg x c])
    have hwb := weighted_field hr φ x b d (by dsimp [d]; linarith only [coercive_dist_nonneg x a, coercive_dist_nonneg x b, coercive_dist_nonneg x c])
    have hwc := weighted_field hr φ x c d (by dsimp [d]; linarith only [coercive_dist_nonneg x a, coercive_dist_nonneg x b, coercive_dist_nonneg x c])
    have hφa : |φ a| ≤ Real.exp |φ a| := by linarith only [Real.add_one_le_exp |φ a|]
    have hp := field_product (abs_nonneg (φ a)) (abs_nonneg (φ b)) (abs_nonneg (φ c))
    have hraw : |φ a * (s * (φ b * φ c) - A b c)| ≤
        27 * (Real.exp |φ a| + Real.exp |φ b| + Real.exp |φ c|) + B * Real.exp |φ a| := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans ?_
      simp only [abs_mul, mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by positivity) hs₀) (abs_nonneg _)).trans
        (by linarith only [hp])) (by rw [mul_comm B]; gcongr; exact hA b c)
    have hs := mul_le_mul_of_nonneg_left hraw (Real.exp_nonneg (-r * d))
    have hscaled : Real.exp (-r * d) * |φ a * (s * (φ b * φ c) - A b c)| ≤ W := by
      dsimp only [W]
      nlinarith only [hs, hwa, hwb, hwc, mul_le_mul_of_nonneg_left hwa hB]
    have h := mul_le_mul_of_nonneg_right hscaled (Real.exp_nonneg (r * d))
    rw [mul_comm (Real.exp (-r * d)), mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, mul_one] at h
    exact h
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, |F ![x,a,b,c]| * |φ a * (s * (φ b * φ c) - A b c)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      simpa only [mul_assoc, abs_mul] using Finset.abs_sum_le_sum_abs
        (fun c => F ![x,a,b,c] * φ a * (s * (φ b * φ c) - A b c)) Finset.univ
    _ ≤ W * (∑ a, ∑ b, ∑ c,
        Real.exp (r * (torusDist x a + torusDist x b + torusDist x c)) * |F ![x,a,b,c]|) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      rw [← mul_assoc W, mul_comm (W * _)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hterm a b c) (abs_nonneg _)
    _ ≤ W * norm4 (4 * r) F := mul_le_mul_of_nonneg_left (weighted_row_le r F x) hW
    _ ≤ _ := by
      dsimp only [W]
      rw [mul_right_comm (81 + B)]
      apply mul_le_mul_of_nonneg_left henv
      exact mul_nonneg (by positivity) ((weighted_row_le r F x).trans'
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity))

/-- The two fixed derivative sites contribute a distance weight. The
remaining two slots can be filled by fields or a bounded covariance. -/
theorem quartic_row_two {r : ℝ} (hr : 0 ≤ r) (F : (Fin 4 → TorusSite N) → ℝ)
    (φ : TorusField N) (x y : TorusSite N) (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    {s B : ℝ} (hs₀ : |s| ≤ 1) (hB : 0 ≤ B) (hA : ∀ a b, |A a b| ≤ B) :
    |∑ a, ∑ b, F ![x,y,a,b] * (s * (φ a * φ b) - A a b)| ≤
      (27 * (2 + Real.exp 1) + B) * norm4 (4 * r) F * envGrowth r 1 ![x,y] φ := by
  let W := (27 * (2 + Real.exp 1) + B) * (Real.exp (-r * torusDist x y) * fieldSum r φ x)
  have hW : 0 ≤ W := by dsimp [W]; positivity [fieldSum_nonneg r φ x]
  have hterm (a b : TorusSite N) :
      |s * (φ a * φ b) - A a b| ≤ W *
        Real.exp (r * (torusDist x y + torusDist x a + torusDist x b)) := by
    let d := torusDist x a + torusDist x b
    have hwa := weighted_field hr φ x a d (le_add_of_nonneg_right (coercive_dist_nonneg _ _))
    have hwb := weighted_field hr φ x b d (le_add_of_nonneg_left (coercive_dist_nonneg _ _))
    have hwd : Real.exp (-r * d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
        (add_nonneg (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _)))
    have hd := hwd.trans (fieldSum_one r φ x)
    have hraw : |s * (φ a * φ b) - A a b| ≤
        27 * (Real.exp |φ a| + Real.exp |φ b| + Real.exp 1) + B := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul]
      refine add_le_add ((mul_le_of_le_one_left (by positivity) hs₀).trans ?_) (hA a b)
      simpa only [mul_one] using (field_product (abs_nonneg (φ a)) (abs_nonneg (φ b)) zero_le_one)
    have hs := mul_le_mul_of_nonneg_left hraw (Real.exp_nonneg (-r * d))
    have hscaled : Real.exp (-r * d) * |s * (φ a * φ b) - A a b| ≤
        (27 * (2 + Real.exp 1) + B) * fieldSum r φ x := by
      nlinarith only [hs, hwa, hwb, mul_le_mul_of_nonneg_left hd (Real.exp_nonneg 1),
        mul_le_mul_of_nonneg_left hd hB]
    have h := mul_le_mul_of_nonneg_right hscaled (Real.exp_nonneg (r * d))
    rw [mul_comm (Real.exp (-r * d)), mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, mul_one] at h
    convert h using 1
    dsimp only [W, d]
    rw [show r * (torusDist x y + torusDist x a + torusDist x b) =
      r * torusDist x y + r * (torusDist x a + torusDist x b) by ring, Real.exp_add]
    have hcancel : Real.exp (-r * torusDist x y) * Real.exp (r * torusDist x y) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc
      _ = (Real.exp (-r * torusDist x y) * Real.exp (r * torusDist x y)) *
          ((27 * (2 + Real.exp 1) + B) * fieldSum r φ x *
            Real.exp (r * (torusDist x a + torusDist x b))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hpart : (∑ a, ∑ b, Real.exp (r * (torusDist x y + torusDist x a + torusDist x b)) *
      |F ![x,y,a,b]|) ≤ norm4 (4 * r) F :=
    (Finset.single_le_sum (f := fun z => ∑ a, ∑ b,
      Real.exp (r * (torusDist x z + torusDist x a + torusDist x b)) * |F ![x,z,a,b]|)
      (fun z _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_univ y)).trans (weighted_row_le r F x)
  have henv := env_at_anchor r φ ![x,y] x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, coercive_dist_self x,
    zero_add] at henv
  calc
    _ ≤ ∑ a, ∑ b, |F ![x,y,a,b]| * |s * (φ a * φ b) - A a b| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun b => F ![x,y,a,b] * (s * (φ a * φ b) - A a b)) Finset.univ
    _ ≤ W * (∑ a, ∑ b, Real.exp (r * (torusDist x y + torusDist x a + torusDist x b)) *
        |F ![x,y,a,b]|) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      rw [← mul_assoc W, mul_comm (W * _)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hterm a b) (abs_nonneg _)
    _ ≤ W * norm4 (4 * r) F := mul_le_mul_of_nonneg_left hpart hW
    _ ≤ _ := by
      dsimp only [W]
      rw [mul_right_comm (27 * (2 + Real.exp 1) + B)]
      apply mul_le_mul_of_nonneg_left henv
      exact mul_nonneg (by positivity) ((Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity).trans hpart)

end Phi44.Proofs.Cum
