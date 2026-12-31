module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! Cancellation of the quadratic mass derivative in the fitted shape and
the explicit leading term of the derivative in paper lines 2375–2379. -/

namespace Phi44.Proofs

open Filter Set
open scoped Matrix Topology ContDiff

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν t : ℝ} {H : TorusField N → ℝ}

private theorem tangent_total_hasDerivAt {F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => F s i j) (D i j) x) :
    HasDerivAt (fun s => matrixTotal (F s)) (matrixTotal D) x :=
  HasDerivAt.fun_sum fun j _ => h 0 j

private theorem tangent_moment_hasDerivAt {F : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => F s i j) (D i j) x) :
    HasDerivAt (fun s => secondMoment (F s)) (secondMoment D) x :=
  HasDerivAt.fun_sum fun j _ => (h 0 j).const_mul (firstCoordSq j)

omit [NeZero b] in
private theorem tangent_row_sub (A B : Matrix (TorusSite N) (TorusSite N) ℝ) :
    matrixTotal (A - B) = matrixTotal A - matrixTotal B := by
  simp only [matrixTotal, Matrix.sub_apply, Finset.sum_sub_distrib]

omit [NeZero b] in
private theorem tangent_moment_sub (A B : Matrix (TorusSite N) (TorusSite N) ℝ) :
    secondMoment (A - B) = secondMoment A - secondMoment B := by
  simp only [secondMoment, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- At zero mass defect the derivative of the fitted projection itself
contributes zero. The projection also kills the derivative of precision. -/
public theorem tangent_shape_mass_derivative
    (hν : 0 < ν) (ht : 0 < t)
    {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (ha : ∀ x y, HasDerivAt (fun s => refAvgHessian b m N ν s H x y) (D x y) t)
    (hT : ∀ x y, DifferentiableAt ℝ (fun s => refInvDerivT b m N ν s x y) t)
    (hzero : matrixTotal (coordB b m N t H ν) = 0)
    (hden : matrixTotal (refInvDerivT b m N ν t) ≠ 0) :
    HasDerivAt (fun s => coordPsi b m N s H ν)
      (shapeDefect b m N ν t D) t := by
  have hn := (isOpen_Ioi.prod isOpen_Ioi).mem_nhds
    (show (ν, t) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hν, ht⟩)
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => (ν, s)) t := by fun_prop
  have hB (x y : TorusSite N) : HasDerivAt (fun s => coordB b m N s H ν x y)
      ((D - refInvDerivT b m N ν t) x y) t := by
    have hp : DifferentiableAt ℝ (fun s => (refCov b m N ν s)⁻¹ x y) t :=
      ((((referenceMatricesContDiff b N m).1 x y).2.contDiffAt hn).comp t hc).differentiableAt (by simp)
    exact (ha x y).sub hp.hasDerivAt
  have hB₀ := tangent_total_hasDerivAt hB
  have hB₂ := tangent_moment_hasDerivAt hB
  have hT₀ := tangent_total_hasDerivAt
    (D := Matrix.of fun x y => deriv (fun s => refInvDerivT b m N ν s x y) t)
    (fun x y => (hT x y).hasDerivAt)
  have hT₂ := tangent_moment_hasDerivAt
    (D := Matrix.of fun x y => deriv (fun s => refInvDerivT b m N ν s x y) t)
    (fun x y => (hT x y).hasDerivAt)
  have hd := hB₂.sub ((hB₀.mul hT₂).div hT₀ hden)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, hzero, zero_mul, sub_zero, add_zero,
    tangent_row_sub, tangent_moment_sub, shapeDefect]
  field_simp
  ring

/-- Derivative of the Gaussian precision total in line 2375. -/
public theorem tangent_total_reference_deriv {τ t : ℝ} (hd : 1 + t * τ ≠ 0) :
    HasDerivAt (fun s => s * (1 + s * τ)⁻¹) (((1 + t * τ)⁻¹) ^ 2) t := by
  have hf := (hasDerivAt_id t).div (((hasDerivAt_id t).mul_const τ).const_add 1) hd
  refine (hf.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_mul_inv])).congr_deriv ?_
  dsimp only [id_eq]
  rw [inv_pow, inv_eq_one_div, div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd)]
  ring

/-- Totals of the averaged Hessian inherit the entry derivatives. -/
public theorem tangent_average_total_deriv {E : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ} {s : ℝ}
    (h : ∀ x y, HasDerivAt (fun u => E u x y) (D x y) s) :
    HasDerivAt (fun u => matrixTotal (E u)) (matrixTotal D) s :=
  tangent_total_hasDerivAt h

end Phi44.Proofs
