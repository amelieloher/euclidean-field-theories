module

public import Phi44Eps.Statements.S20.GainStatements
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Summing the conditional error over the sites

Line 9012: the product of the two weights can be estimated by their squares.
This needs the absolute mass of the product kernel and no derivatives of the
coefficient.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock}

/-- The spatial sum of an error bounded by a product of weights. -/
theorem weighted_error (v q r : B.Fld) (e : TorusSite B.N → TorusSite B.N → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hr : ∀ x, 0 ≤ r x) (he : ∀ x y, |e x y| ≤ D * r x * r y) :
    |∑ x, ∑ y, v x * v y * q (x - y) * e x y| ≤
      D * (∑ z, |q z|) * ∑ x, v x ^ 2 * r x ^ 2 := by
  let a := fun x => |v x| * r x
  have ha (x : TorusSite B.N) : 0 ≤ a x := mul_nonneg (abs_nonneg _) (hr x)
  have hpt (x y : TorusSite B.N) : |v x * v y * q (x - y) * e x y| ≤
      D * |q (x - y)| * ((a x ^ 2 + a y ^ 2) / 2) := by
    have h := mul_le_mul_of_nonneg_left (he x y) (show 0 ≤ |v x| * |v y| * |q (x - y)| by positivity)
    simp only [abs_mul]
    calc
      _ ≤ |v x| * |v y| * |q (x - y)| * (D * r x * r y) := h
      _ = D * |q (x - y)| * (a x * a y) := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a x - a y)]) (by positivity)
  have hx (x : TorusSite B.N) : ∑ y, |q (x - y)| = ∑ z, |q z| :=
    Equiv.sum_comp (Equiv.subLeft x) fun z => |q z|
  have hy (y : TorusSite B.N) : ∑ x, |q (x - y)| = ∑ z, |q z| :=
    Equiv.sum_comp (Equiv.subRight y) fun z => |q z|
  calc
    _ ≤ ∑ x, |∑ y, v x * v y * q (x - y) * e x y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, |v x * v y * q (x - y) * e x y| := sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, D * |q (x - y)| * ((a x ^ 2 + a y ^ 2) / 2) := sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
    _ = D / 2 * ((∑ x, ∑ y, |q (x - y)| * a x ^ 2) + ∑ x, ∑ y, |q (x - y)| * a y ^ 2) := by
      simp only [mul_add, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    _ = _ := by
      have h₁ : ∑ x, ∑ y, |q (x - y)| * a x ^ 2 = (∑ z, |q z|) * ∑ x, a x ^ 2 := by
        simp_rw [← sum_mul, hx]
        rw [mul_sum]
      have h₂ : ∑ x, ∑ y, |q (x - y)| * a y ^ 2 = (∑ z, |q z|) * ∑ x, a x ^ 2 := by
        rw [sum_comm]
        simp_rw [← sum_mul, hy]
        rw [mul_sum]
      rw [h₁, h₂]
      have heq : ∑ x, a x ^ 2 = ∑ x, v x ^ 2 * r x ^ 2 := by simp only [a, mul_pow, sq_abs]
      rw [heq]
      ring

end Phi44Eps.Proofs.LowerSquare
