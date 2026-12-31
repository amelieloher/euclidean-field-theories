module

public import Phi44.Statements.Foundations.Fnd.Gaussian

/-!
# Covariances of Gaussian linear observations

Matrix identities from paper lines 608–611 and 1665.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

public theorem gaussianObservationCovariance : GaussianObservation.covariance.Stmt := by
  intro X Y _ _ _ _ C T hC
  let A := C⁻¹ + Tᵀ * T
  let B := T * C * Tᵀ + 1
  let G := A⁻¹
  let J := G * Tᵀ
  have hA : A.PosDef := hC.inv.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (PosSemidef.one : (1 : Matrix Y Y ℝ).PosSemidef).conjTranspose_mul_mul_same T)
  have hB : B.PosDef := PosDef.posSemidef_add (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hC.posSemidef.mul_mul_conjTranspose_same T) PosDef.one
  have hCd := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hAd := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBd := (isUnit_iff_isUnit_det B).mp hB.isUnit
  have hGt : Gᵀ = G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hp : A * (C * Tᵀ) = Tᵀ * B := by
    rw [show A = C⁻¹ + Tᵀ * T from rfl, show B = T * C * Tᵀ + 1 from rfl]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc C⁻¹ C,
      nonsing_inv_mul C hCd, Matrix.one_mul, add_comm]
    simp only [Matrix.mul_assoc]
  have hJB : J * B = C * Tᵀ := by
    change (A⁻¹ * Tᵀ) * B = _
    rw [Matrix.mul_assoc, ← hp, nonsing_inv_mul_cancel_left A _ hAd]
  refine ⟨hA, hB, ?_, ?_⟩
  · change C = G + J * B * Jᵀ
    rw [hJB, show Jᵀ = T * G by simp only [J, transpose_mul, transpose_transpose, hGt]]
    calc
      C = (C * A) * G := (mul_nonsing_inv_cancel_right A C hAd).symm
      _ = G + (C * Tᵀ) * (T * G) := by
        rw [show A = C⁻¹ + Tᵀ * T from rfl, Matrix.mul_add, mul_nonsing_inv C hCd,
          Matrix.add_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
  · change J = C * Tᵀ * B⁻¹
    rw [← hJB, mul_nonsing_inv_cancel_right B _ hBd]

end Phi44.Proofs
