module

public import SigmaModel.Statements.Bg.Lattice.GreenEstimates
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries

/-!
# Lattice summability for the Green energy bounds

The sums at L2588 and L2606 use the square lattice and the Euclidean radius.
This file proves absolute summability for inverse powers of order at least four.
-/

public section

namespace SigmaModel.Bg.GreenBounds

theorem latticeRadius_nonneg (x : Lattice) : 0 ≤ latticeRadius x :=
  norm_nonneg _

theorem abs_coord_le_latticeRadius (x : Lattice) (i : Fin 2) :
    |(x i : ℝ)| ≤ latticeRadius x := by
  have hR : latticeRadius x ^ 2 = ∑ j, (x j : ℝ) ^ 2 := by
    simp [latticeRadius, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  refine le_of_pow_le_pow_left₀ two_ne_zero (latticeRadius_nonneg x) ?_
  rw [sq_abs, hR]
  exact Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
    (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)

private theorem summable_int_inverse_sq :
    Summable (fun z : ℤ => 1 / (1 + |(z : ℝ)|) ^ 2) := by
  have h : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine h.congr fun k => ?_
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), add_comm]
  · refine h.congr fun k => ?_
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), add_comm]

/-- The majorants used for the fourth powers are summable on the square lattice. -/
theorem summable_inverse_radius {m : ℕ} (hm : 4 ≤ m) :
    Summable (fun x : Lattice => 1 / (1 + latticeRadius x) ^ m) := by
  let e : Lattice ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  have hh := summable_int_inverse_sq.mul_of_nonneg summable_int_inverse_sq
    (fun _ => by positivity) (fun _ => by positivity)
  have h := e.summable_iff.mpr hh
  refine h.of_nonneg_of_le (fun x => by positivity [latticeRadius_nonneg x]) fun x => ?_
  change _ ≤ (1 / (1 + |(x 0 : ℝ)|) ^ 2) * (1 / (1 + |(x 1 : ℝ)|) ^ 2)
  have hx := latticeRadius_nonneg x
  rw [div_mul_div_comm, one_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    _ ≤ (1 + latticeRadius x) ^ 2 * (1 + latticeRadius x) ^ 2 := by
      gcongr <;> exact abs_coord_le_latticeRadius x _
    _ = (1 + latticeRadius x) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hm

end SigmaModel.Bg.GreenBounds
