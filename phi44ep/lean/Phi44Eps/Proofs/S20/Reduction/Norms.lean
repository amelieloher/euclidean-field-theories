module

public import Phi44Eps.Statements.S20.WeightStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Norms and averages on the torus

Paper `paper/phi44eps.tex`, Step 1 of the proof of Lemma 20.11 (line 9043). The triangle inequality and the Cauchy–Schwarz inequality for `|v| = √(sqNorm v)`, and three facts on convolutions with a kernel `q ≥ 0` of sum one: they do not increase
`|v|` and `|∇v|` (`average_norm_le`, `average_grad_le`), and `|q * v - v| ≤ 3 (∑ q(y)|y|) |∇v|` (`average_sub_le`; line 9060: "The two functions differ by at most `Cr_0|∇w|`"). For the translate by `z` this is `translate_sub_le`.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerReduction

open LowerKernel

variable {N : ℕ} [NeZero N]

private theorem norm_toLp (v : TorusField N) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (TorusSite N))‖ = √(sqNorm v) := by
  rw [PiLp.norm_eq_of_L2, sqNorm]
  simp only [Real.norm_eq_abs, sq_abs]

theorem sqNorm_nonneg (v : TorusField N) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _

theorem nrm_add_le (v w : TorusField N) : √(sqNorm (v + w)) ≤ √(sqNorm v) + √(sqNorm w) := by
  rw [← norm_toLp, ← norm_toLp, ← norm_toLp]
  exact norm_add_le _ _

/-- The Cauchy–Schwarz inequality. -/
theorem abs_sum_mul_le (b z : TorusField N) : |∑ x, b x * z x| ≤ √(sqNorm b) * √(sqNorm z) := by
  rw [← Real.sqrt_mul (sqNorm_nonneg b), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem nrm_abs (v : TorusField N) : √(sqNorm fun x => |v x|) = √(sqNorm v) := by simp only [sqNorm, sq_abs]

/-- A convolution with a kernel `q ≥ 0` of sum one does not increase the norm. -/
theorem average_norm_le {q : TorusField N} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) (v : TorusField N) : √(sqNorm (Matrix.circulant q *ᵥ v)) ≤ √(sqNorm v) := by
  refine (LowerSmoothing.conv_norm_le q v).trans_eq ?_
  rw [sum_congr rfl fun x _ => abs_of_nonneg (hq x), h1, one_mul]

variable {B : LowerBlock}

/-- Nor does it increase the norm of the gradient. -/
theorem average_grad_le {q : B.Fld} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) (v : B.Fld) : B.sqGrad (Matrix.circulant q *ᵥ v) ≤ B.sqGrad v := by
  refine sum_le_sum fun i _ => ?_
  have h2 : torusDiff i (Matrix.circulant q *ᵥ v) = Matrix.circulant q *ᵥ torusDiff i v := by
    funext x
    have e (w : B.Fld) : Matrix.circulant q *ᵥ w = fun x => ∑ y, q y * w (x - y) := funext fun x => conv_comm q w x
    rw [e, e, torusDiff_conv]
  rw [h2]
  exact (Real.sqrt_le_sqrt_iff (sqNorm_nonneg _)).1 (average_norm_le hq h1 _)

theorem sqGrad_nonneg (v : B.Fld) : 0 ≤ B.sqGrad v := sum_nonneg fun _ _ => sqNorm_nonneg _

/-- A convolution with a kernel `q ≥ 0` of sum one changes `v` by at most the first moment of `q` times the gradient. -/
theorem average_sub_le {q : B.Fld} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) (v : B.Fld) :
    √(sqNorm (Matrix.circulant q *ᵥ v - v)) ≤ (∑ y, q y * torusNorm y) * (3 * √(B.sqGrad v)) := by
  classical
  set p : B.Fld := q - Pi.single 0 1 with hp
  have h2 : Matrix.circulant p *ᵥ v = Matrix.circulant q *ᵥ v - v := by
    rw [hp, Matrix.circulant_sub, Matrix.circulant_single_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h3 : ∑ y, p y = 0 := by simp [hp, h1]
  rw [← h2]
  refine (LowerSmoothing.conv_grad_le B p v h3).trans (mul_le_mul_of_nonneg_right (sum_le_sum fun y _ => ?_) (by positivity))
  rcases eq_or_ne y 0 with rfl | hy
  · rw [torusNorm_zero, mul_zero, mul_zero]
  · rw [hp, Pi.sub_apply, Pi.single_eq_of_ne hy, sub_zero, abs_of_nonneg (hq y)]

/-- The change of `v` under a translation. -/
theorem translate_sub_le (v : B.Fld) (z : TorusSite B.N) : √(∑ x, (v (x - z) - v x) ^ 2) ≤ torusNorm z * (3 * √(B.sqGrad v)) := by
  classical
  have h := average_sub_le (B := B) (q := Pi.single z 1) (fun x => by rw [Pi.single_apply]; split_ifs <;> norm_num) (by simp) v
  have h2 : (Matrix.circulant (Pi.single z 1 : B.Fld) *ᵥ v - v) = fun x => v (x - z) - v x := by
    funext x
    rw [Pi.sub_apply]
    congr 1
    refine (conv_comm (Pi.single z 1 : B.Fld) v x).trans ?_
    simp [Pi.single_apply]
  rw [h2] at h
  refine h.trans_eq ?_
  congr 1
  simp [Pi.single_apply]

end Phi44Eps.Proofs.LowerReduction
