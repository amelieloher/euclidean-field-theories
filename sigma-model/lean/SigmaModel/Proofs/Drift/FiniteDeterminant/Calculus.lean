module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Bg.Gauss.Charts.LogDerivative
import SigmaModel.Proofs.Drift.OneStep.InverseJet

/-!
# Log determinant coefficients for DriftFiniteDeterminant

Jacobi's formula and the first inverse variation, L2225–2229 and L2243.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator

namespace SigmaModel.DriftFiniteDet

open Bg.ChartEstimates

noncomputable local instance {ι : Type} [Fintype ι] :
    TopologicalSpace (Matrix ι ι ℝ) :=
  @UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@MetricSpace.toPseudoMetricSpace _ (inferInstance : MetricSpace (Matrix ι ι ℝ))))

private theorem path_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B D : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => A + u • B + u ^ 2 • D) (B + (2 * t) • D) t := by
  simpa using (((hasDerivAt_id t).smul_const B).const_add A).fun_add
    ((hasDerivAt_pow 2 t).smul_const D)

private theorem log_path_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B D : Matrix ι ι ℝ) (t : ℝ) (ht : (A + t • B + t ^ 2 • D).det ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log (A + u • B + u ^ 2 • D).det)
      (((A + t • B + t ^ 2 • D)⁻¹ * (B + (2 * t) • D)).trace) t := by
  have h := (hasFDerivAt_logDet _ ht).comp_hasDerivAt t (path_deriv A B D t)
  change HasDerivAt _ (matrixTrace ((A + t • B + t ^ 2 • D)⁻¹ * (B + (2 * t) • D))) t at h
  simpa only [matrixTrace_apply, Function.comp_def] using h

/-- The first two coefficients are the single and double insertions. -/
theorem log_det_coefficients {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B D : Matrix ι ι ℝ) (hA : IsUnit A) (q : ℝ) :
    let f := fun t : ℝ => q * Real.log (A + t • B + t ^ 2 • D).det
    let C := A⁻¹
    driftFiniteCoeff 1 f = q * (C * B).trace ∧
      driftFiniteCoeff 2 f = q * ((C * D).trace - (C * B * C * B).trace / 2) := by
  intro f C
  let K := fun t : ℝ => A + t • B + t ^ 2 • D
  have hK0 : K 0 = A := by simp [K]
  have hK : ContDiff ℝ 2 K :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  have hU : IsUnit (K 0) := hK0 ▸ hA
  have hu : ∀ᶠ t in nhds (0 : ℝ), IsUnit (K t) :=
    hK.continuous.continuousAt (Units.isOpen.mem_nhds hU)
  have hderiv : deriv f =ᶠ[nhds 0] fun t =>
      q * ((K t)⁻¹ * (B + (2 * t) • D)).trace := by
    filter_upwards [hu] with t ht
    exact ((log_path_deriv A B D t
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ht))).const_mul q).deriv
  have hK' : deriv K 0 = B := by
    simpa [K] using (path_deriv A B D 0).deriv
  have hInv := DriftMapOneStepBounds.inverse_path_jet K 0 hK.contDiffAt hU
  simp only [hK', hK0, ← Matrix.nonsing_inv_eq_ringInverse] at hInv
  have hI : HasDerivAt (fun t => (K t)⁻¹) (-(C * B * C)) 0 := by
    have h := (hInv.1.differentiableAt (by decide)).hasDerivAt
    rw [hInv.2.1] at h
    exact h
  have hV : HasDerivAt (fun t : ℝ => B + (2 * t) • D) ((2 : ℝ) • D : Matrix ι ι ℝ) 0 := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const D).const_add B
  have hProduct := hI.mul hV
  have hTrace := matrixTrace.hasFDerivAt.comp_hasDerivAt 0 hProduct
  have hSecond := hTrace.const_mul q
  constructor
  · rw [driftFiniteCoeff, iteratedDeriv_one, hderiv.eq_of_nhds]
    simp [K, C]
  · rw [driftFiniteCoeff, iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
    change deriv (fun t => q * ((K t)⁻¹ * (B + (2 * t) • D)).trace) 0 / _ = _
    rw [show deriv (fun t => q * ((K t)⁻¹ * (B + (2 * t) • D)).trace) 0 =
        q * ((-(C * B * C) * B + C * ((2 : ℝ) • D)).trace) by
      have h := hSecond.deriv
      change deriv (fun t => q * matrixTrace ((K t)⁻¹ * (B + (2 * t) • D))) 0 =
        q * matrixTrace (-(C * B * C) * (B + (2 * 0) • D) + (K 0)⁻¹ * (2 : ℝ) • D) at h
      simpa only [matrixTrace_apply, hK0, C, mul_zero, zero_smul, add_zero] using h]
    rw [Matrix.trace_add, neg_mul, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul]
    norm_num [smul_eq_mul]
    ring

end SigmaModel.DriftFiniteDet
