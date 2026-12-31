module

public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates

/-!
# Ambient projection and rotations in DensityTransferBound (L1509–L1514)

Represent the moving tangent law by its full-rank extension in independent radial
coordinates. The projections are constant in the reference frames.
-/

public section

namespace SigmaModel.DensityTransferBound

open Matrix GaussianCoordinates ObsJets
open scoped Matrix

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Orthogonal tangent projection in the base coordinates. -/
def projectionMatrix (T : ι → Sph n) : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ :=
  (tangentRows T)ᵀ * tangentRows T

theorem projectionMatrix_hermitian (T : ι → Sph n) : (projectionMatrix T).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, projectionMatrix,
    Matrix.transpose_mul, Matrix.transpose_transpose]

theorem projectionMatrix_idem (T : ι → Sph n) :
    projectionMatrix T * projectionMatrix T = projectionMatrix T := by
  rw [projectionMatrix, ← Matrix.mul_assoc, Matrix.mul_assoc (tangentRows T)ᵀ,
    (orthogonalFrame T).row, Matrix.mul_one]

theorem projectionMatrix_action (T : ι → Sph n) (v : ι → Amb n) :
    projectionMatrix T *ᵥ flatten v = flatten (fun x => tang (T x : Amb n) (v x)) := by
  rw [projectionMatrix, ← Matrix.mulVec_mulVec, tangentRows_transpose_mulVec,
    tangentRows_project]
  simp only [unflatten_flatten]

/-- Block diagonal matrix of sitewise endomorphisms. -/
@[expose] def siteMatrix (A : ι → SpinEnd n) : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ :=
  fun p q => if p.1 = q.1 then (matrixEnd n).symm (A p.1) p.2 q.2 else 0

theorem siteMatrix_action (A : ι → SpinEnd n) (v : ι → Amb n) :
    siteMatrix A *ᵥ flatten v = flatten (fun x => A x (v x)) := by
  funext p
  have h := matrixEnd_apply ((matrixEnd n).symm (A p.1)) (v p.1)
  rw [AlgEquiv.apply_symm_apply] at h
  change _ = (A p.1 (v p.1)).ofLp p.2
  rw [h]
  simp [siteMatrix, Matrix.mulVec, Fintype.sum_prod_type, dotProduct, flatten, ite_mul]

omit [Fintype ι] in
theorem siteMatrix_transpose (A : ι → SpinEnd n) :
    (siteMatrix A)ᵀ = siteMatrix (fun x => star (A x)) := by
  ext p q
  by_cases h : p.1 = q.1
  · have h' : q.1 = p.1 := h.symm
    simp only [siteMatrix, Matrix.transpose_apply, ite_eq_left h', ite_eq_left h]
    rw [h]
    have hs : (matrixEnd n).symm (star (A q.1)) = star ((matrixEnd n).symm (A q.1)) := by
      apply (matrixEnd n).injective
      rw [AlgEquiv.apply_symm_apply, matrixEnd_star, AlgEquiv.apply_symm_apply]
    rw [hs, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  · simp [siteMatrix, h, Ne.symm h]

theorem siteMatrix_mul (A B : ι → SpinEnd n) :
    siteMatrix A * siteMatrix B = siteMatrix (fun x => A x * B x) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  let v := unflatten (Pi.single i (1 : ℝ))
  change siteMatrix A *ᵥ (siteMatrix B *ᵥ flatten v) =
    siteMatrix (fun x => A x * B x) *ᵥ flatten v
  rw [siteMatrix_action, siteMatrix_action, siteMatrix_action]
  rfl

omit [Fintype ι] in
theorem siteMatrix_one : siteMatrix (fun _ : ι => (1 : SpinEnd n)) = 1 := by
  ext p q
  rcases p with ⟨x, i⟩
  rcases q with ⟨y, j⟩
  by_cases h : x = y
  · subst y
    simp [siteMatrix, Matrix.one_apply]
  · simp [siteMatrix, h]

/-- Inverse rotations act orthogonally on the retained ambient coordinates. -/
theorem rotationMatrix_orthogonal (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) :
    let M := siteMatrix (fun x => (R x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    M * Mᵀ = 1 := by
  intro M
  rw [siteMatrix_transpose, siteMatrix_mul]
  have he : (fun x => (R x).symm.toContinuousLinearEquiv.toContinuousLinearMap *
      star (R x).symm.toContinuousLinearEquiv.toContinuousLinearMap) = fun _ => 1 := by
    funext x
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm,
      LinearIsometryEquiv.symm_symm]
    ext1 v
    exact (R x).symm_apply_apply v
  rw [he, siteMatrix_one]

end

end SigmaModel.DensityTransferBound
