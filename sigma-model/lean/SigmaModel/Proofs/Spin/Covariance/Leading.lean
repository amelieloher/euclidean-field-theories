module

public import SigmaModel.Proofs.Spin.Source.ExpectedLeading
public import SigmaModel.Statements.Spin.Covariance
public import SigmaModel.Statements.Spin.CovarianceExpansion
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic

/-!
# Leading tangent Gaussian covariance

L3688–L3691. The trace of the tangent projection is n minus one.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinSource SpinActionExpansion
open scoped RealInnerProductSpace

/-- The degree-one readout is the inverse of the isometric tensor reindexing. -/
theorem rankOne_eq {n : ℕ} (v : Tensor n 1) :
    spinRankOne v = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.funUnique (Fin 1) (Fin n))).toLinearIsometry v := by
  ext j
  rfl

/-- The sum of squared lengths of the projected coordinate basis equals the
dimension of the tangent space. -/
theorem tangent_trace {n : ℕ} (e : Sph n) :
    (∑ j : Fin n, inner ℝ (spinProj e (EuclideanSpace.single j 1))
      (spinProj e (EuclideanSpace.single j 1))) = (n : ℝ) - 1 := by
  have he (j : Fin n) : inner ℝ (e : Amb n) (EuclideanSpace.single j 1) = e.1 j := by
    rw [PiLp.inner_apply]
    simp [EuclideanSpace.single]
  have he' : inner ℝ (e : Amb n) (e : Amb n) = 1 := by simp
  have hs (j : Fin n) : inner ℝ (spinProj e (EuclideanSpace.single j 1))
      (spinProj e (EuclideanSpace.single j 1)) = 1 - e.1 j ^ 2 := by
    unfold spinProj
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left]
    have h : inner ℝ (EuclideanSpace.single j 1) (e : Amb n) = e.1 j :=
      (real_inner_comm _ _).trans (he j)
    simp only [h, he, he', starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    simp
    ring
  simp_rw [hs, Finset.sum_sub_distrib]
  have h := EuclideanSpace.norm_sq_eq (e : Amb n)
  simp only [norm_eq_of_mem_sphere, one_pow, Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  simp

/-- The projection of a coordinate unit vector under a weighted row. -/
theorem projectedRow_single {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (e : Sph n) (p : X → ℝ) (i : X × Fin n) :
    projectedRowCLM e p (Pi.single i 1) =
      p i.1 • spinProj e (EuclideanSpace.single i.2 1) := by
  rw [projectedRowCLM_apply]
  have h : (WithLp.toLp 2 (coordinateRow p (Pi.single i 1)) : Amb n) =
      p i.1 • EuclideanSpace.single i.2 1 := by
    rcases i with ⟨x, j⟩
    ext k
    change coordinateRow p (Pi.single (x, j) 1) k =
      p x * (EuclideanSpace.single j 1 : Amb n) k
    simp only [coordinateRow, Prod.mk.injEq, Pi.single_apply,
      EuclideanSpace.single]
    by_cases h : k = j
    · subst k
      simp
    · simp [h]
  rw [h, ← chartTangentCLM_apply, map_smul, chartTangentCLM_apply]

/-- Contracted covariance of two projected linear rows under an affine Gaussian. -/
theorem projected_row_covariance {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (e : Sph n) (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (m : X × Fin n → ℝ) (p q : X → ℝ) :
    spinContractedCovariance (gaussianCoords m (spinCovCoords n C))
      (projectedRowCLM e p) (projectedRowCLM e q) =
        ((n : ℝ) - 1) * ∑ x, ∑ y, p x * C x y * q y := by
  let P := spinCovCoords n C
  let L := projectedRowCLM e p
  let R := projectedRowCLM e q
  let D := (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).bilinearComp L R
  unfold spinContractedCovariance
  rw [gaussian_linear_mean P m L, gaussian_linear_mean P m R]
  change (∫ z, inner ℝ (L z - L m) (R z - R m) ∂gaussianCoords m P) = _
  simp_rw [← map_sub]
  rw [← Homotopy.gaussian_coords_translate m P,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]
  change (∫ z, D z z ∂gaussianCoords 0 P) = _
  rw [gaussian_bilinear_mean P hP 0 D]
  simp only [map_zero, zero_add]
  have hD (i j : X × Fin n) :
      (D (Pi.single i 1)) (Pi.single j 1) =
      p i.1 * q j.1 * inner ℝ (spinProj e (EuclideanSpace.single i.2 1))
        (spinProj e (EuclideanSpace.single j.2 1)) := by
    change inner ℝ (projectedRowCLM e p (Pi.single i 1))
      (projectedRowCLM e q (Pi.single j 1)) = _
    rw [projectedRow_single, projectedRow_single, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp_rw [hD, smul_eq_mul]
  change (∑ i : X × Fin n, ∑ j : X × Fin n,
    (if i.2 = j.2 then C i.1 j.1 else 0) *
      (p i.1 * q j.1 * inner ℝ (spinProj e (EuclideanSpace.single i.2 1))
        (spinProj e (EuclideanSpace.single j.2 1)))) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show (∑ x : X, ∑ i : Fin n, ∑ y : X, C x y *
      (p x * q y * inner ℝ (spinProj e (EuclideanSpace.single i 1))
        (spinProj e (EuclideanSpace.single i 1)))) =
      ∑ x : X, ∑ y : X, (p x * C x y * q y) *
        (∑ i : Fin n, inner ℝ (spinProj e (EuclideanSpace.single i 1))
          (spinProj e (EuclideanSpace.single i 1))) by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring]
  rw [tangent_trace]
  simp_rw [← Finset.sum_mul]
  ring

end SigmaModel.SpinCovarianceProof
