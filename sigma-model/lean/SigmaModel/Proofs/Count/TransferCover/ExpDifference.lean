module

public import Mathlib.Analysis.Complex.Trigonometric

/-! The bound for the exponential of a mask change (L7028). -/

public section

namespace SigmaModel

/-- A local Lipschitz estimate for the complex exponential with an explicit
bound at one endpoint. -/
theorem norm_exp_sub_exp_le_of_norm_sub_le_one (z w : ℂ) (h : ‖z - w‖ ≤ 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * Real.exp ‖w‖ * ‖z - w‖ := by
  have he : Complex.exp z - Complex.exp w =
      Complex.exp w * (Complex.exp (z - w) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    abel
  rw [he, Complex.norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp w.re * (2 * ‖z - w‖) :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (Real.exp_nonneg _)
    _ ≤ Real.exp ‖w‖ * (2 * ‖z - w‖) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))) (by positivity)
    _ = _ := by ring

end SigmaModel
