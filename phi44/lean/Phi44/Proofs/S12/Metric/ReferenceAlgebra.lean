module

public import Phi44.Proofs.S12.Metric.MeanLinearStep
public import Phi44.Defs.S7.Reference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Algebra.Order.Star.Real

/-!
# The reference equation in the mean-link calculation

Paper line 3982 uses the inverse of the Gaussian conditional
precision. Its positivity also gives symmetry of the fine reference
precision needed when polarizing the mean-Hessian bound.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

/-- Gaussian precision and mean-link algebra in the native types. -/
public theorem metric_reference_algebra {b N : ℕ} [NeZero b] [NeZero N]
    (j : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    let P := (refCov b j (b * N) ν t)⁻¹
    let T := blockAvg b N
    P.IsSymm ∧ IsUnit (P + Tᵀ * T).det ∧
      (P + Tᵀ * T) * refJ b j N ν t = Tᵀ := by
  intro P T
  have hP : P.PosDef := ((referenceMatricesPosDef (b * N)).2 b j ν t hν ht).2.inv
  have hGram : (Tᵀ * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self T
  have hdet := (Matrix.isUnit_iff_isUnit_det (P + Tᵀ * T)).mp (hP.add_posSemidef hGram).isUnit
  refine ⟨Matrix.isHermitian_iff_isSymm.mp hP.isHermitian, hdet, ?_⟩
  change (P + Tᵀ * T) * ((P + Tᵀ * T)⁻¹ * Tᵀ) = Tᵀ
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

end Phi44.Proofs
