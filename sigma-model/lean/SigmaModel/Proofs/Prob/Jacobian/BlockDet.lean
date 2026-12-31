module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Block triangular determinants (P2:L1845)
-/

public section

namespace SigmaModel.ProbJacobian

/-- Determinant of a lower block-triangular linear map on a product. -/
theorem det_lower_block {R E H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    [AddCommGroup H] [Module R H] [Module.Free R H] [Module.Finite R H]
    (L : E × H →ₗ[R] E × H) (A : E →ₗ[R] E) (B : H →ₗ[R] H)
    (hA : ∀ p, (L p).1 = A p.1) (hB : ∀ y, (L (0,y)).2 = B y) :
    LinearMap.det L = LinearMap.det A * LinearMap.det B := by
  classical
  let b := Module.Free.chooseBasis R E
  let c := Module.Free.chooseBasis R H
  let C : E →ₗ[R] H := (LinearMap.snd R E H).comp (L.comp (LinearMap.inl R E H))
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0
        (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c B) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, C, hA, hB]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

end SigmaModel.ProbJacobian

