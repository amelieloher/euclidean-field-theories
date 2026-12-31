module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Phi44Eps.Proofs.S20.Kernels.Weight

/-!
# Polarization of the connected term

Paper lines 9020–9022. Translation preserves the squared norm; the loss in
replacing the product of two coefficients by their squared norm is bounded by
one half of the weighted squared translation difference.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock}

private theorem translation_sq_le (v : B.Fld) (z : TorusSite B.N) :
    ∑ x, (v x - v (x - z)) ^ 2 ≤ 9 * torusNorm z ^ 2 * B.sqGrad v := by
  classical
  let q : B.Fld := fun w => (if w = z then 1 else 0) - (if w = 0 then 1 else 0)
  have hq : ∑ w, q w = 0 := by simp [q, sum_sub_distrib]
  have hq' : ∑ w, |q w| * torusNorm w ≤ torusNorm z := by
    calc
      _ ≤ ∑ w, ((if w = z then 1 else 0) + (if w = 0 then 1 else 0)) * torusNorm w := by
        refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (LowerKernel.torusNorm_nonneg w)
        dsimp only [q]
        split_ifs <;> norm_num
      _ = _ := by simp [add_mul, sum_add_distrib, LowerKernel.torusNorm_zero]
  have hc : (Matrix.circulant q *ᵥ v) = fun x => v (x - z) - v x := by
    funext x
    rw [Matrix.mulVec, dotProduct]
    change (∑ w, q (x - w) * v w) = _
    rw [LowerKernel.conv_comm]
    simp [q, sub_mul, sum_sub_distrib]
  have h := (LowerSmoothing.conv_grad_le B q v hq).trans
    (mul_le_mul_of_nonneg_right hq' (by positivity))
  rw [hc, sqNorm] at h
  have hG : 0 ≤ B.sqGrad v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ ∑ x, (v (x - z) - v x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hS, mul_pow, mul_pow, Real.sq_sqrt hG] at h1
  have he : ∑ x, (v x - v (x - z)) ^ 2 = ∑ x, (v (x - z) - v x) ^ 2 := sum_congr rfl fun _ _ => by ring
  rw [he]
  nlinarith only [h1]

/-- The spatial error made in line 9020, for an arbitrary real kernel. -/
theorem polarization_error (v q : B.Fld) :
    |(∑ x, ∑ y, v x * v y * q (x - y)) - (∑ z, q z) * sqNorm v| ≤
      (9 / 2) * (∑ z, |q z| * torusNorm z ^ 2) * B.sqGrad v := by
  have hshift (z : TorusSite B.N) : ∑ x, v (x - z) ^ 2 = sqNorm v :=
    Equiv.sum_comp (Equiv.subRight z) (fun x => v x ^ 2)
  have he : ∑ x, ∑ y, v x * v y * q (x - y) = ∑ z, q z * ∑ x, v x * v (x - z) := by
    calc
      _ = ∑ x, ∑ z, v x * v (x - z) * q z := by
        refine sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (Equiv.subLeft x)]
        exact sum_congr rfl fun z _ => by simp
      _ = _ := by rw [sum_comm]; simp only [mul_sum]; exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  have hp (z : TorusSite B.N) : (∑ x, v x * v (x - z)) - sqNorm v =
      -(1 / 2) * ∑ x, (v x - v (x - z)) ^ 2 := by
    have heq : ∑ x, (v x - v (x - z)) ^ 2 = ∑ x, (v x ^ 2 + v (x - z) ^ 2 - 2 * (v x * v (x - z))) :=
      sum_congr rfl fun _ _ => by ring
    rw [heq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hshift]
    change _ = -(1 / 2) * (sqNorm v + sqNorm v - 2 * (∑ x, v x * v (x - z)))
    ring
  rw [he, sum_mul, ← sum_sub_distrib]
  calc
    _ = |∑ z, q z * ((∑ x, v x * v (x - z)) - sqNorm v)| := by
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, |q z * ((∑ x, v x * v (x - z)) - sqNorm v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, (9 / 2) * (|q z| * torusNorm z ^ 2) * B.sqGrad v := by
      refine sum_le_sum fun z _ => ?_
      have hsum : 0 ≤ ∑ x, (v x - v (x - z)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      simp only [hp, abs_mul, abs_neg, abs_of_nonneg hsum, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc _ ≤ |q z| * (1 / 2 * (9 * torusNorm z ^ 2 * B.sqGrad v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (translation_sq_le v z) (by norm_num)) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [← sum_mul, ← mul_sum]

end Phi44Eps.Proofs.LowerSquare
