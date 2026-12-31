module

public import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Jacobi's formula for the log determinant, used in `JetNormMatrixLogDet`
at L1509–1514. -/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator

namespace SigmaModel.Bg.ChartEstimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixTrace : Matrix ι ι ℝ →L[ℝ] ℝ := ∑ i, matrixEntry i i

theorem matrixTrace_apply (A : Matrix ι ι ℝ) : matrixTrace A = A.trace := by
  simp only [matrixTrace, _root_.sum_apply, Matrix.trace, matrixEntry_apply, Matrix.diag_apply]

theorem normTraceApply (A : Matrix ι ι ℝ) :
    ‖matrixTrace A‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  rw [matrixTrace_apply, Matrix.trace]
  exact (norm_sum_le_of_le _ (fun i _ => normEntryLeMatrix A i i)).trans_eq (by simp)

theorem matrixDetSmooth (n : WithTop ℕ∞) : ContDiff ℝ n (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  change ContDiffAt ℝ n (fun Z : Matrix ι ι ℝ => Z.det) A
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  exact (matrixEntry (σ i) i).contDiff.contDiffAt

private theorem hasDerivAt_det_one_add (X : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • X).det) X.trace 0 := by
  let p : Polynomial ℝ :=
    ((1 : Matrix ι ι (Polynomial ℝ)) + (Polynomial.X : Polynomial ℝ) • X.map Polynomial.C).det
  have hp := p.hasDerivAt 0
  change HasDerivAt (fun t => p.eval t) (Polynomial.derivative p |>.eval 0) 0 at hp
  have hcoeff : (Polynomial.derivative p).eval 0 = X.trace :=
    Matrix.derivative_det_one_add_X_smul X
  rw [hcoeff] at hp
  have he (t : ℝ) : p.eval t = (1 + t • X).det := by
    change (Polynomial.evalRingHom t) p = _
    rw [(Polynomial.evalRingHom t).map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply]
    split <;> simp [mul_comm]
  simpa only [he] using hp

noncomputable local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  (inferInstance : MetricSpace (Matrix ι ι ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem determinantDirectional (A X : Matrix ι ι ℝ) (hA : IsUnit A) :
    fderiv ℝ Matrix.det A X = A.det * (A⁻¹ * X).trace := by
  have hd := (matrixDetSmooth (ι := ι) 1).differentiable (by simp) A
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add A
  simp only [id_eq, one_smul] at hline
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h₂ := (hasDerivAt_det_one_add (A⁻¹ * X)).const_mul A.det
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have he (t : ℝ) : (A + t • X).det = A.det * (1 + t • (A⁻¹ * X)).det := by
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ hunit]
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall he))

theorem hasFDerivAt_logDet (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    HasFDerivAt (fun X => Real.log X.det)
      (matrixTrace.comp (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹)) A := by
  have hd := (matrixDetSmooth (ι := ι) 1).differentiable (by simp) A
  have h := (Real.hasDerivAt_log hA).comp_hasFDerivAt A hd.hasFDerivAt
  have he : A.det⁻¹ • fderiv ℝ Matrix.det A =
      matrixTrace.comp (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹) := by
    ext X
    change A.det⁻¹ * fderiv ℝ Matrix.det A X = matrixTrace (A⁻¹ * X)
    rw [matrixTrace_apply]
    have hunit := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    rw [determinantDirectional A X hunit,
      ← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  convert h using 1
  · rfl
  · exact he.symm

end SigmaModel.Bg.ChartEstimates
