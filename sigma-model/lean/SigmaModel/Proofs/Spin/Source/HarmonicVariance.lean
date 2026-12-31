module

public import SigmaModel.Proofs.Spin.Source.HarmonicTrace
public import SigmaModel.Proofs.Spin.Source.TraceBasis
public import SigmaModel.Proofs.Spin.Source.RowBilinear

/-!
# The harmonic variance correction
L3494–L3500. The scalar row variance contracts the Hessian in the
tangent directions, producing the negative harmonic eigenvalue.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory
open scoped RealInnerProductSpace

open SpinActionExpansion

/-- The ambient frame gives the tangent trace after projecting away the pole. -/
theorem projected_harmonic_trace {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) :
    let D := fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)
    (∑ i : Fin n, D (spinProj e (EuclideanSpace.single i 1))
      (spinProj e (EuclideanSpace.single i 1))) =
        (-(l : ℝ) * ((l : ℝ) + n - 2)) • harmonic l (e : Amb n) := by
  intro D
  let B := stdOrthonormalBasis ℝ (SpinTangent e)
  let C := HarmonicsZonal.poleBasis e B
  let Q := D.bilinearComp (chartTangentCLM e) (chartTangentCLM e)
  have ht := bilinear_trace_basis Q (EuclideanSpace.basisFun (Fin n) ℝ) C
  have hQ (x y : Amb n) : Q x y = D (spinProj e x) (spinProj e y) := by
    change D (chartTangentCLM e x) (chartTangentCLM e y) = _
    rw [chartTangentCLM_apply, chartTangentCLM_apply]
  have hzero : spinProj e (e : Amb n) = 0 := by
    simp [spinProj]
  have htan (i : Fin (Module.finrank ℝ (SpinTangent e))) :
      spinProj e (B i : Amb n) = B i := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B i).property
    simp [spinProj, h]
  have hC : (∑ j, Q (C j) (C j)) = ∑ i, D (B i : Amb n) (B i : Amb n) := by
    rw [Fintype.sum_option]
    simp only [C, HarmonicsZonal.poleBasis_none, HarmonicsZonal.poleBasis_some,
      hQ, hzero, map_zero, zero_add, htan]
  rw [hC] at ht
  have htrace := normalized_ambient_tangent_trace (l := l) hn hl e B
  simp_rw [iteratedFDeriv_two_apply] at htrace
  calc
    _ = ∑ i, Q (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        simp [hQ, EuclideanSpace.basisFun_apply]
    _ = _ := ht.trans htrace

/-- Expected second harmonic coefficient of a projected Gaussian row. -/
theorem harmonic_row_variance {X : Type} [Fintype X] [DecidableEq X] {n l : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n)
    (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (m : X × Fin n → ℝ) (p : X → ℝ) :
    let μ := gaussianCoords m (spinCovCoords n C)
    let v := ∑ x, ∑ y, p x * C x y * p y
    let D := fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)
    let w := fun z => spinProj e (WithLp.toLp 2 (coordinateRow p z))
    (∫ z, (1 / 2 : ℝ) • D (w z) (w z) ∂μ) =
      (1 / 2 : ℝ) • D (w m) (w m) -
        (v * ((l : ℝ) * (l + n - 2)) / 2) • harmonic l (e : Amb n) := by
  intro μ v D w
  let L := (chartTangentCLM e).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  let Q := D.bilinearComp L L
  have h := coordinateRow_bilinear C hP m p Q
  change (∫ z, Q (coordinateRow p z) (coordinateRow p z) ∂μ) =
    Q (coordinateRow p m) (coordinateRow p m) + v • ∑ i, Q (Pi.single i 1) (Pi.single i 1) at h
  have hQ (x y : Fin n → ℝ) : Q x y =
      D (spinProj e (WithLp.toLp 2 x)) (spinProj e (WithLp.toLp 2 y)) := by
    change D (chartTangentCLM e (WithLp.toLp 2 x))
      (chartTangentCLM e (WithLp.toLp 2 y)) = _
    rw [chartTangentCLM_apply, chartTangentCLM_apply]
  have htrace : (∑ i, Q (Pi.single i 1) (Pi.single i 1)) =
      (-(l : ℝ) * ((l : ℝ) + n - 2)) • harmonic l (e : Amb n) := by
    simpa [hQ, EuclideanSpace.single] using projected_harmonic_trace (l := l) hn hl e
  rw [htrace] at h
  simp_rw [hQ] at h
  change (∫ z, D (w z) (w z) ∂μ) = D (w m) (w m) +
    v • ((-(l : ℝ) * ((l : ℝ) + n - 2)) • harmonic l (e : Amb n)) at h
  rw [integral_smul, h, smul_add, smul_smul, smul_smul]
  change (1 / 2 : ℝ) • D (w m) (w m) +
      ((1 / 2 : ℝ) * v * (-(l : ℝ) * ((l : ℝ) + n - 2))) • harmonic l (e : Amb n) = _
  rw [show (1 / 2 : ℝ) * v * (-(l : ℝ) * ((l : ℝ) + n - 2)) =
      -(v * ((l : ℝ) * ((l : ℝ) + n - 2)) / 2) by ring]
  simp only [neg_smul, sub_eq_add_neg]

end SigmaModel.SpinSource
