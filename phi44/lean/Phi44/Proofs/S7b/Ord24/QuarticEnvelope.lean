module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Diagonal evaluation of a quartic envelope

This is the Hölder bound on the quartic error tensor in paper line 1501.
The weighted Cauchy–Schwarz inequality is applied twice.
-/

open Finset

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N]

private theorem weightedFourthPower {I : Type*} [Fintype I] (v f : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    (∑ i, v i * |f i|) ^ 4 ≤ (∑ i, v i) ^ 3 * ∑ i, v i * f i ^ 4 := by
  let V := ∑ i, v i
  have hV : 0 ≤ V := sum_nonneg fun i _ => hv i
  have hs : (∑ i, v i * |f i|) ^ 2 ≤ V * ∑ i, v i * f i ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hv i)
      (fun i _ => mul_nonneg (hv i) (sq_nonneg _)) (fun i _ => ?_)
    rw [mul_pow, sq_abs]
    exact le_of_eq (by ring)
  have ht : (∑ i, v i * f i ^ 2) ^ 2 ≤ V * ∑ i, v i * f i ^ 4 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hv i)
      (fun i _ => by positivity [hv i]) (fun i _ => le_of_eq (by ring))
  calc
    _ = ((∑ i, v i * |f i|) ^ 2) ^ 2 := by ring
    _ ≤ (V * ∑ i, v i * f i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs _
    _ = V ^ 2 * (∑ i, v i * f i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ V ^ 2 * (V * ∑ i, v i * f i ^ 4) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring

/-- An envelope bound on a quartic tensor controls its evaluation at
four copies of the same field. -/
public theorem quarticEnvelope {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (P : (Fin 4 → TorusSite N) → ℝ)
    (hP : ∀ ys, |P ys| ≤ A * env (4 * r) w ys) (f : TorusField N) :
    |∑ ys : Fin 4 → TorusSite N, P ys * ∏ i, f (ys i)| ≤
      A * (convexExpMass r) ^ 3 * ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4 := by
  let a := fun x y : TorusSite N => Real.exp (-(4 * r) * torusDist x y)
  let e := fun x y : TorusSite N => Real.exp (-r * torusDist x y)
  have hmono (x y : TorusSite N) : a x y ≤ e x y :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr]) (Real.sqrt_nonneg _))
  have hm (x : TorusSite N) : ∑ y, a x y ≤ convexExpMass r :=
    (sum_le_sum fun y _ => hmono x y).trans (convex_sum_exp r hr x)
  have hrow (x : TorusSite N) : (∑ y, a x y * |f y|) ^ 4 ≤
      (convexExpMass r) ^ 3 * ∑ y, e x y * f y ^ 4 := by
    refine (weightedFourthPower (a x) f (fun _ => Real.exp_nonneg _)).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.exp_nonneg _) (hm x) _)
      (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hmono x y) (by positivity))
      (sum_nonneg fun y _ => by positivity [Real.exp_nonneg (-(4 * r) * torusDist x y)])
      (pow_nonneg ((sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hm x)) _)
  have he (ys : Fin 4 → TorusSite N) :
      (A * env (4 * r) w ys) * ∏ i, |f (ys i)| =
        ∑ x, A * (w x * ∏ i, a x (ys i) * |f (ys i)|) := by
    unfold env
    simp_rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Real.exp_sum, prod_mul_distrib]
    unfold a
    ring
  calc
    _ ≤ ∑ ys : Fin 4 → TorusSite N, (A * env (4 * r) w ys) * ∏ i, |f (ys i)| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ys _ => ?_)
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_right (hP ys) (prod_nonneg fun _ _ => abs_nonneg _)
    _ = A * ∑ x, w x * (∑ y, a x y * |f y|) ^ 4 := by
      simp only [he]
      rw [sum_comm]
      have ht (x : TorusSite N) :
          (∑ ys : Fin 4 → TorusSite N, ∏ i, a x (ys i) * |f (ys i)|) = (∑ y, a x y * |f y|) ^ 4 := by
        simpa only [prod_const, card_univ, Fintype.card_fin] using
          (Fintype.prod_sum (fun (_ : Fin 4) y => a x y * |f y|)).symm
      simp_rw [← mul_sum, ht]
    _ ≤ A * ∑ x, w x * ((convexExpMass r) ^ 3 * ∑ y, e x y * f y ^ 4) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hw x)) hA
    _ = _ := by
      have heq : (∑ x, w x * ∑ y, e x y * f y ^ 4) =
          ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4 := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by unfold e; ring
      simp_rw [mul_left_comm (w _) ((convexExpMass r) ^ 3), ← mul_sum]
      rw [heq]
      ring

end Phi44.Proofs.Ord24
