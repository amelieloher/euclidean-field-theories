module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Angle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GaussianHomotopyAffine

The constant and affine cases at L4463–4493, for the angle homotopy.
The coefficient in place of the heat integral at L4482 comes from integrating
cosine times sine.
-/

public section

open MeasureTheory Finset Matrix
open scoped Matrix

namespace SigmaModel.Bg
namespace Homotopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem jets_affine_coord (M : Matrix ι ι ℝ) (a : ι → ℝ) (j : ι) :
    HasPolynomialJets (fun x => (a + M *ᵥ x) j) := by
  let g (k : ι) (x : ι → ℝ) := M j k * x k
  have h : (fun x => (a + M *ᵥ x) j) = (fun _ => a j) + ∑ k, g k := by
    funext x
    simp [mulVec, dotProduct, g, Finset.sum_apply]
  rw [h]
  exact jets_add (jets_const _) (jets_sum univ fun k _ =>
    jets_mul (jets_const _) (jets_proj k))

theorem coordDeriv_affine_coord (M : Matrix ι ι ℝ) (a : ι → ℝ) (x : ι → ℝ) (j k : ι) :
    coordDeriv k (fun y => (a + M *ᵥ y) j) x = M j k := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := M.mulVecLin.toContinuousLinearMap
  let L' : (ι → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp L
  have hd : HasFDerivAt (fun y => (a + M *ᵥ y) j) L' x := L'.hasFDerivAt.const_add (a j)
  rw [coordDeriv, hd.fderiv]
  change (M *ᵥ Pi.single k 1) j = _
  simp only [mulVec_apply, dotProduct_single, mul_one, row_apply]

theorem integral_cos_mul_sin :
    ∫ t in Set.Ioc 0 (Real.pi / 2), Real.cos t * Real.sin t = 1 / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.sin t ^ 2 / 2)
      (Real.cos t * Real.sin t) t := by
    convert ((Real.hasDerivAt_sin t).pow 2).div_const 2 using 1
    ring
  have hc : Continuous (fun t => Real.cos t * Real.sin t) :=
    Real.continuous_cos.mul Real.continuous_sin
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi / 2) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by positivity)] at h
  simpa using h

end Homotopy

open Homotopy in
theorem GaussianHomotopyAffine.proof : GaussianHomotopyAffine.Stmt := by
  intro ι _ _ P M m a z hP i j
  let F (x : ι → ℝ) := a + M *ᵥ x
  have H (i j : ι) := GaussianAngleDerivative.proof P m z (fun x => F x j) hP
    (jets_affine_coord M a j) i
  have he (i j : ι) (t : ℝ) :
      (∫ x, x i * F (gaussianAngle m z x t) j ∂gaussianCoords 0 P) =
        Real.sin t * ∑ k, P i k * M j k := by
    rw [(H i j).2 t |>.2.2]
    have hd (k : ι) (x : ι → ℝ) : coordDeriv k (fun y => F y j) x = M j k :=
      coordDeriv_affine_coord M a x j k
    simp only [hd]
    simp
  change gaussianG1 P m F z i j = _
  unfold gaussianG1 wedgeCoeffs
  simp_rw [integral_sub ((H i j).2 _ |>.1) ((H j i).2 _ |>.1), he]
  have hs (t : ℝ) : Real.cos t * (Real.sin t * ∑ k, P i k * M j k -
      Real.sin t * ∑ k, P j k * M i k) =
      (Real.cos t * Real.sin t) * ((∑ k, P i k * M j k) - ∑ k, P j k * M i k) := by ring
  simp_rw [hs, integral_mul_const, integral_cos_mul_sin]
  have hsym (k : ι) : P j k = P k j := by
    simpa only [star_trivial] using hP.isHermitian.apply k j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [hsym, mul_comm (P _ _) (M _ _)]

end SigmaModel.Bg
