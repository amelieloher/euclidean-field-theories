module

public import Phi44.Defs.S8a.StepObjects
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Quadratic terms in the step expansion

The Gaussian reference and the mass perturbation in paper lines 1859
and 2033 have constant Hessians and no higher derivatives.
-/

open Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def stepA_matrixBilinear (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    TorusField N →L[ℝ] TorusField N →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap)

private theorem stepA_matrixBilinear_apply (A : Matrix (TorusSite N) (TorusSite N) ℝ) (x y : TorusField N) :
    stepA_matrixBilinear A x y = x ⬝ᵥ (A *ᵥ y) := by
  simp only [stepA_matrixBilinear, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rfl

/-- Smoothness of the reference and mass quadratic observables. -/
public theorem stepA_quad_smooth (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    ContDiff ℝ ∞ (fun x : TorusField N => (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x))) := by
  simp_rw [← stepA_matrixBilinear_apply]
  fun_prop

private theorem stepA_quad_fderiv (A : Matrix (TorusSite N) (TorusSite N) ℝ) (x : TorusField N) :
    fderiv ℝ (fun y : TorusField N => (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y))) x =
      (1 / 2 : ℝ) • (stepA_matrixBilinear A + (stepA_matrixBilinear A).flip) x := by
  have hd := ((stepA_matrixBilinear A).hasFDerivAt_of_bilinear (hasFDerivAt_id x)
    (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  rw [show (fun y : TorusField N => (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y))) =
      fun y => (1 / 2 : ℝ) * stepA_matrixBilinear A (id y) (id y) by
    simp only [id_eq, stepA_matrixBilinear_apply], hd.fderiv]
  ext v
  simp only [id_eq, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]

private theorem stepA_quad_deriv_two (A : Matrix (TorusSite N) (TorusSite N) ℝ) (x : TorusField N)
    (v : Fin 2 → TorusField N) :
    iteratedFDeriv ℝ 2 (fun y : TorusField N => (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y))) x v =
      (1 / 2 : ℝ) * ((v 0 ⬝ᵥ (A *ᵥ v 1)) + (v 1 ⬝ᵥ (A *ᵥ v 0))) := by
  rw [iteratedFDeriv_two_apply]
  have hf : fderiv ℝ (fun y : TorusField N => (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y))) =
      ⇑((1 / 2 : ℝ) • (stepA_matrixBilinear A + (stepA_matrixBilinear A).flip)) :=
    funext fun y => stepA_quad_fderiv A y
  rw [hf, ContinuousLinearMap.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply,
    stepA_matrixBilinear_apply, smul_eq_mul]

/-- At every field the Hessian of a symmetric quadratic form is its matrix. -/
public theorem stepA_quad_hessian (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : Aᵀ = A) (φ : TorusField N) : hessian (fun x => (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x))) φ = A := by
  ext x y
  simp only [hessian, Matrix.of_apply, derivEntry, stepA_quad_deriv_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, single_dotProduct, one_mul, mulVec_single_one, Matrix.col, transpose_apply]
  have hh : A y x = A x y := congrFun (congrFun hA x) y
  rw [hh]
  ring

/-- Quadratic terms vanish at every derivative order beyond two. -/
public theorem stepA_quad_higher (A : Matrix (TorusSite N) (TorusSite N) ℝ) {j : ℕ} (hj : 3 ≤ j) :
    iteratedFDeriv ℝ j (fun x : TorusField N => (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x))) = 0 := by
  let Q : TorusField N → ℝ := fun x => (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x))
  have htwo : iteratedFDeriv ℝ 2 Q = fun _ => iteratedFDeriv ℝ 2 Q 0 := by
    funext x
    ext v
    exact (stepA_quad_deriv_two A x v).trans (stepA_quad_deriv_two A 0 v).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero =>
    change iteratedFDeriv ℝ (3 + 0) Q = 0
    rw [Nat.add_zero, iteratedFDeriv_succ_eq_comp_left, htwo, fderiv_fun_const]
    ext x v
    simp
  | succ k ih =>
    change iteratedFDeriv ℝ (3 + (k + 1)) Q = 0
    rw [← Nat.add_assoc, iteratedFDeriv_succ_eq_comp_left, ih, fderiv_zero]
    ext x v
    simp

/-- The order-two matrix of the mass perturbation is symmetric. -/
public theorem stepA_massDirection_symm {b m : ℕ} [NeZero b] {ν t : ℝ}
    (hC : ∀ᶠ v in nhds t, (refCov b m N ν v).PosDef) :
    (refInvDerivT b m N ν t)ᵀ = refInvDerivT b m N ν t := by
  ext x y
  simp only [transpose_apply, refInvDerivT, Matrix.of_apply]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hC] with v hv
  have hs : ((refCov b m N ν v)⁻¹)ᵀ = (refCov b m N ν v)⁻¹ := by
    rw [transpose_nonsing_inv, hv.posSemidef.isHermitian.isSymm.eq]
  exact congrFun (congrFun hs x) y

/-- The interaction splits into the mass, Wick quartic and remainder. -/
public theorem stepA_stepV_split {b m : ℕ} [NeZero b] (ν t r g : ℝ) (H : TorusField N → ℝ) :
    stepV b m N ν t H = fun φ =>
      quarticPart b m N ν t g φ + (ν * r * massQuad b m N ν t φ + stepVr b m N ν t r g H φ) := by
  have hz : massQuad b m N ν t 0 = 0 := by simp [massQuad]
  funext φ
  simp only [stepV, stepVr, expandRemainder, hz, mul_zero, sub_zero]
  ring

end Phi44.Proofs
