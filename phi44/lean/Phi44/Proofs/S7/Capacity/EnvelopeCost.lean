module

public import Phi44.Proofs.S7.Capacity.Weighted
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear bounds for exponential envelopes

Paper lines 1096 and 1174–1178. An envelope bounded kernel acts between
the weighted square sums. Polynomial factors in the separation can be
absorbed by reducing the rate.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Uniform envelope bound between the two weighted square sums. -/
public theorem capacity_envelope_bilinear {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w u v : TorusField N), (∀ x, 0 ≤ w x) →
      ∑ y, ∑ x, |u x| * env r w ![x, y] * |v y| ≤
        B * (Real.sqrt (capacityR r w u) * Real.sqrt (capacityR r w v)) := by
  obtain ⟨B, hB, hmass⟩ := capacity_exp_mass hr
  refine ⟨B, hB, ?_⟩
  intro N _ w u v hw
  let e (z x : TorusSite N) := Real.exp (-r * torusDist z x)
  let A (f : TorusField N) (z : TorusSite N) := ∑ x, e z x * |f x|
  let Q (f : TorusField N) (z : TorusSite N) := ∑ x, e z x * f x ^ 2
  have hQ (f : TorusField N) (z : TorusSite N) : 0 ≤ Q f z :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hA (f : TorusField N) (z : TorusSite N) : 0 ≤ A f z :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hAQ (f : TorusField N) (z : TorusSite N) : A f z ≤ Real.sqrt B * Real.sqrt (Q f z) := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => Real.sqrt (e z x))
      (fun x => Real.sqrt (e z x) * |f x|)
    have he₀ (x : TorusSite N) : Real.sqrt (e z x) ^ 2 = e z x := Real.sq_sqrt (Real.exp_pos _).le
    simp only [mul_pow, he₀, sq_abs] at hh
    have he (x : TorusSite N) : Real.sqrt (e z x) * (Real.sqrt (e z x) * |f x|) = e z x * |f x| := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Real.exp_pos _).le]
    simp only [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmass N z)) (Real.sqrt_nonneg _))
  have hreorder : ∑ y, ∑ x, |u x| * env r w ![x, y] * |v y| =
      ∑ z, w z * (A u z * A v z) := by
    simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_sum, sum_mul]
    conv_lhs =>
      arg 2
      intro y
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [sum_comm]
    simp only [A, mul_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    dsimp only [e]
    rw [show -r * (torusDist z x + torusDist z y) = -r * torusDist z x + -r * torusDist z y by ring,
      Real.exp_add]
    ring
  rw [hreorder]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun z => Real.sqrt (w z * Q u z))
    (fun z => Real.sqrt (w z * Q v z))
  simp only [Real.sq_sqrt (mul_nonneg (hw _) (hQ _ _))] at hcs
  have hrw (f : TorusField N) : ∑ z, w z * Q f z = capacityR r w f := by
    simp only [capacityR, Q, e, mul_sum, mul_assoc]
  calc
    _ ≤ ∑ z, B * (Real.sqrt (w z * Q u z) * Real.sqrt (w z * Q v z)) := by
      refine sum_le_sum fun z _ => ?_
      calc
        _ ≤ w z * ((Real.sqrt B * Real.sqrt (Q u z)) * (Real.sqrt B * Real.sqrt (Q v z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hAQ u z) (hAQ v z) (hA v z) (by positivity)) (hw z)
        _ = _ := by
          rw [Real.sqrt_mul (hw z), Real.sqrt_mul (hw z)]
          have hB' := Real.sq_sqrt hB.le
          have hw' := Real.sq_sqrt (hw z)
          nlinarith only [congrArg (fun x => x * (w z * (Real.sqrt (Q u z) * Real.sqrt (Q v z)))) hB',
            congrArg (fun x => B * (x * (Real.sqrt (Q u z) * Real.sqrt (Q v z)))) hw']
    _ ≤ _ := by
      rw [← mul_sum, ← hrw u, ← hrw v]
      refine mul_le_mul_of_nonneg_left ?_ hB.le
      simpa only [Real.sq_sqrt (mul_nonneg (hw _) (hQ _ _))] using hcs

/-- Quadratic separation costs two powers of the inverse rate and
can otherwise be absorbed in half the exponential decay. -/
public theorem capacity_exp_absorb_sq {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    d ^ 2 * Real.exp (-r * d) ≤ (8 / r ^ 2) * Real.exp (-(r / 2) * d) := by
  have hh := Real.pow_div_factorial_le_exp (x := r * d / 2) (by positivity) 2
  norm_num at hh
  have h : d ^ 2 ≤ (8 / r ^ 2) * Real.exp (r * d / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith only [hh]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Quadratic separation times an envelope can be absorbed at half the
rate. -/
public theorem capacity_envelope_distance_sq {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (w : TorusField N) (hw : ∀ x, 0 ≤ w x) (x y : TorusSite N) :
    torusDist x y ^ 2 * env r w ![x, y] ≤ (8 / r ^ 2) * env (r / 2) w ![x, y] := by
  simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm _ (w z), mul_left_comm _ (w z)]
  apply mul_le_mul_of_nonneg_left _ (hw z)
  have hdist := coercive_dist_triangle x z y
  rw [coercive_dist_comm x z] at hdist
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2) (Real.exp_pos _).le).trans
    (capacity_exp_absorb_sq hr (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end Phi44.Proofs
