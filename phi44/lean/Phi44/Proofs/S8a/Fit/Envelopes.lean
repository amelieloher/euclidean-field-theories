module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.FieldSimp

/-! Uniform row sums and second moments for the envelopes at lines 1760–1766. -/

open Finset Matrix

namespace Phi44.Proofs.Fit

variable {N : ℕ} [NeZero N] {r : ℝ}

public theorem envelope_sum (hr : 0 < r) {k : ℕ} (xs : Fin k → TorusSite N) :
    ∑ y, env r 1 (Fin.cons y xs) ≤ convexExpMass r * env r 1 xs := by
  simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_add, Real.exp_add, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr z) (Real.exp_nonneg _)

public theorem envelope_sum_two (hr : 0 < r) {k : ℕ} (xs : Fin k → TorusSite N) :
    ∑ x, ∑ y, env r 1 (Fin.cons y (Fin.cons x xs)) ≤ convexExpMass r ^ 2 * env r 1 xs := by
  calc
    _ ≤ ∑ x, convexExpMass r * env r 1 (Fin.cons x xs) :=
      sum_le_sum fun x _ => envelope_sum hr _
    _ ≤ _ := by
      rw [← mul_sum, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (envelope_sum hr xs) (convexExpMass_pos hr).le

public theorem total_bound (hr : 0 < r) {E : ℝ} (hE : 0 ≤ E)
    {F : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : ∀ x y, |F x y| ≤ E * env r 1 ![x, y]) :
    |matrixTotal F| ≤ E * (convexExpMass (r / 2)) ^ 2 := by
  unfold matrixTotal
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, E * (convexExpMass (r / 2) * Real.exp (-(r / 2) * torusDist 0 y)) := by
      refine sum_le_sum fun y _ => (hF _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hE
      rw [show -(r / 2) * torusDist 0 y = -r * torusDist 0 y / 2 by ring]
      exact convex_env_pair r hr 0 y
    _ ≤ _ := by
      simp only [← mul_sum]
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (convex_sum_exp _ (by positivity) 0) (convexExpMass_pos (by positivity)).le) hE

private theorem first_coord_le (y : TorusSite N) :
    firstCoordSq y ≤ torusDist 0 y ^ 2 := by
  rw [torusDist_comm, torusDist, Real.sq_sqrt (by positivity)]
  have he := convex_cdist_eq (y 0) (0 : ZMod N)
  rw [sub_zero] at he
  unfold firstCoordSq
  have hs : ((y 0).valMinAbs : ℝ) ^ 2 = (cdist (y 0) (0 : ZMod N) : ℝ) ^ 2 := by
    rw [he, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [hs]
  exact single_le_sum (fun i _ => sq_nonneg (cdist (y i) ((0 : TorusSite N) i) : ℝ)) (mem_univ 0)

private theorem square_times_exp {d : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    d ^ 2 * Real.exp (-r * d / 2) ≤ (4 / r) ^ 2 * Real.exp (-(r / 4) * d) := by
  have hz : (r / 4) * d ≤ Real.exp ((r / 4) * d / 2) := by
    have he := Real.add_one_le_exp ((r / 4) * d / 2 / 2)
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (r / 4) * d / 2 / 2 + 1) he 2
    rw [← Real.exp_nat_mul] at hh
    have hsq : (r / 4) * d ≤ ((r / 4) * d / 2 / 2 + 1)^2 := by
      nlinarith only [sq_nonneg ((r / 4) * d / 2 / 2 - 1)]
    calc
      _ ≤ _ := hsq.trans hh
      _ = _ := by congr 1; push_cast; ring
  have hdiv : d ≤ (4 / r) * Real.exp ((r / 4) * d / 2) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hr).mpr (by linarith only [hz])
  calc
    _ ≤ ((4 / r) * Real.exp ((r / 4) * d / 2)) ^ 2 * Real.exp (-r * d / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hdiv 2) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring

public theorem moment_bound (hr : 0 < r) {E : ℝ} (hE : 0 ≤ E)
    {F : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : ∀ x y, |F x y| ≤ E * env r 1 ![x, y]) :
    |secondMoment F| ≤ E * (convexExpMass (r / 2) * ((4 / r) ^ 2 * convexExpMass (r / 4))) := by
  unfold secondMoment
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y : TorusSite N, E * (convexExpMass (r / 2) *
        ((4 / r) ^ 2 * Real.exp (-(r / 4) * torusDist 0 y))) := by
      refine sum_le_sum fun y _ => ?_
      have hc : 0 ≤ firstCoordSq y := sq_nonneg _
      rw [abs_mul, abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left ((hF 0 y).trans
        (mul_le_mul_of_nonneg_left (convex_env_pair r hr 0 y) hE)) hc).trans ?_
      rw [show firstCoordSq y * (E * (convexExpMass (r / 2) * Real.exp (-r * torusDist 0 y / 2))) =
        E * (convexExpMass (r / 2) * (firstCoordSq y * Real.exp (-r * torusDist 0 y / 2))) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (first_coord_le y) (Real.exp_nonneg _)).trans
          (square_times_exp (Real.sqrt_nonneg _) hr)) (convexExpMass_pos (by positivity)).le) hE
    _ ≤ _ := by
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (convex_sum_exp _ (by positivity) 0) (sq_nonneg _)) (convexExpMass_pos (by positivity)).le) hE

end Phi44.Proofs.Fit
