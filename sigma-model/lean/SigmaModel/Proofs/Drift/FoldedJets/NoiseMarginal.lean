module

public import SigmaModel.Proofs.Drift.PlaneMap.GaussianSymmetry
import all SigmaModel.Proofs.Obs.Gaussian.TangentIntegral

/-!
# The common-pole Gaussian marginal, L2257–2258.
The independent normal component is removed by projection onto the last d coordinates.
-/

public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory
open scoped Matrix Kronecker

noncomputable section

theorem gaussian_tail {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
    (C : Matrix X X ℝ) (hC : C.PosDef) :
    (Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ))).map
      (fun z (i : X × Fin d) => z (i.1,i.2.succ)) =
        Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let f (i : X × Fin d) : X × Fin (d+1) := (i.1,i.2.succ)
  let A : Matrix (X × Fin d) (X × Fin (d+1)) ℝ :=
    fun i j => if f i = j then 1 else 0
  let S := C ⊗ₖ (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
  have hA (z : X × Fin (d+1) → ℝ) : A *ᵥ z = fun i => z (f i) := by
    funext i
    simp [A, Matrix.mulVec, dotProduct]
  have hleft (i : X × Fin d) (j : X × Fin (d+1)) :
      (A*S) i j = S (f i) j := by
    rw [Matrix.mul_apply]
    change (∑ k, (if f i = k then (1:ℝ) else 0) * S k j) = _
    simp
  have hcov : A*S*Aᵀ = C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hleft]
    change (∑ k, S (f i) k * (if f j = k then (1:ℝ) else 0)) = _
    rw [show (∑ k, S (f i) k * (if f j = k then (1:ℝ) else 0)) =
      S (f i) (f j) by simp]
    simp [S, Matrix.kroneckerMap_apply, Matrix.one_apply, f]
  have h := GaussianCoordinates.gaussian_affine_coords A 0 S
    (GaussianCoordinates.componentwise_posDef (n := d+1) hC).posSemidef
  simpa only [zero_add, hA, hcov, f, S] using h

end

end SigmaModel.DriftFoldedJets
