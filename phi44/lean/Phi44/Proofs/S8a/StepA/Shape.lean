module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection in the stiffness equation

The mass term vanishes under the shape defect, and a transported
zero-total remainder contributes just its second moment (paper line 2059).
-/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {b : ℕ} [NeZero b] {m : ℕ}

private theorem shapeDefect_add (ν t : ℝ) (F G : Matrix (TorusSite N) (TorusSite N) ℝ) :
    shapeDefect b m N ν t (F + G) = shapeDefect b m N ν t F + shapeDefect b m N ν t G := by
  simp only [shapeDefect, matrixTotal, secondMoment, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  ring

private theorem shapeDefect_smul (ν t a : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ) :
    shapeDefect b m N ν t (a • F) = a * shapeDefect b m N ν t F := by
  simp only [shapeDefect, matrixTotal, secondMoment, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_left_comm (firstCoordSq _)]
  ring

/-- Apply the shape defect to the decomposition of the averaged Hessian
at the old stiffness, using the zero row total of the transported tensor. -/
public theorem stepA_shapeEquation {ν t a q : ℝ} {H : TorusField N → ℝ}
    (F S E : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hT : matrixTotal (refInvDerivT b m N ν t) ≠ 0)
    (hF : matrixTotal F = 0)
    (hB : coordB b m N t H ν = a • refInvDerivT b m N ν t + F + q • S + E) :
    coordPsi b m N t H ν = q * shapeDefect b m N ν t S + shapeDefect b m N ν t E + secondMoment F := by
  have hm : shapeDefect b m N ν t (refInvDerivT b m N ν t) = 0 := by
    rw [shapeDefect, mul_div_cancel_left₀ _ hT, sub_self]
  have hf : shapeDefect b m N ν t F = secondMoment F := by
    rw [shapeDefect, hF, zero_mul, zero_div, sub_zero]
  rw [coordPsi, hB, shapeDefect_add, shapeDefect_add, shapeDefect_add,
    shapeDefect_smul, shapeDefect_smul, hm, hf, mul_zero, zero_add]
  ring

private theorem firstCoordSq_le_dist_sq (y : TorusSite N) :
    firstCoordSq y ≤ torusDist 0 y ^ 2 := by
  rw [torusDist, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  convert Finset.single_le_sum (f := fun i : Fin 4 => ((cdist ((0 : TorusSite N) i) (y i) : ℕ) : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4)) using 1
  simp only [firstCoordSq, Pi.zero_apply, convex_cdist_eq, zero_sub, ZMod.natAbs_valMinAbs_neg]
  have h : ((↑(y 0).valMinAbs.natAbs : ℤ) : ℝ) = |((y 0).valMinAbs : ℝ)| := by
    rw [← Int.abs_eq_natAbs, Int.cast_abs]
  rw [Int.cast_natCast] at h
  rw [h, sq_abs]

/-- A weighted row bound controls both row functionals, with the
second moment paying the exponential weight at the same rate. -/
public theorem stepA_rowFunctionals {r A : ℝ} (hr : 0 < r)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ A) :
    |matrixTotal F| ≤ A ∧ |secondMoment F| ≤ (2 / r ^ 2) * A := by
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans hF)
    have h : 0 ≤ r * torusDist (0 : TorusSite N) y :=
      mul_nonneg hr.le (Real.sqrt_nonneg _)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp h)
  · unfold secondMoment
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y, (2 / r ^ 2) * (Real.exp (r * torusDist 0 y) * |F 0 y|) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        refine (firstCoordSq_le_dist_sq y).trans ?_
        have h : 0 ≤ r * torusDist (0 : TorusSite N) y :=
          mul_nonneg hr.le (Real.sqrt_nonneg _)
        have hexp := Real.pow_div_factorial_le_exp _ h 2
        norm_num at hexp
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
        linarith only [show torusDist 0 y ^ 2 * r ^ 2 / 2 ≤ _ by simpa [mul_pow, mul_comm] using hexp]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hF (by positivity)

end Phi44.Proofs
