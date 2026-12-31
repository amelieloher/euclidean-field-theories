module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean coordinate sum bound for LiftOneEdge (L3991–L3992).
The basis argument is adapted from SigmaModel/Proofs/Bg/Gauss/Measure/PolynomialMoment.lean. -/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftEdge

/-- Euclidean norm bounded by the absolute sum of its coordinates. -/
theorem norm_le_sum_abs {I : Type*} [Fintype I] (v : EuclideanSpace ℝ I) :
    ‖v‖ ≤ ∑ j, |v j| := by
  classical
  let b := EuclideanSpace.basisFun I ℝ
  have h := norm_sum_le Finset.univ (fun j => ⟪b j, v⟫ • b j)
  rw [b.sum_repr' v] at h
  simpa only [norm_smul, b, EuclideanSpace.basisFun_inner, Real.norm_eq_abs,
    (EuclideanSpace.basisFun I ℝ).orthonormal.norm_eq_one, mul_one] using h

end SigmaModel.LiftEdge
