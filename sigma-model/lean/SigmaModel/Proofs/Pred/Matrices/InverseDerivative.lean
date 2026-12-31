module

public import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Derivative of an invertible matrix path, P2:L2897. -/

public section

namespace SigmaModel.PredMatrices

open scoped Matrix.Norms.Operator

noncomputable local instance {X : Type*} [Fintype X] :
    TopologicalSpace (Matrix X X ℝ) :=
  (inferInstance : MetricSpace (Matrix X X ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- The inverse of a differentiable matrix path at an invertible point. -/
theorem hasDerivAt_matrix_inv {X : Type*} [Fintype X] [DecidableEq X]
    {A : ℝ → Matrix X X ℝ} {D : Matrix X X ℝ} {t : ℝ}
    (hD : HasDerivAt A D t) (hA : IsUnit (A t)) :
    HasDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * D * (A t)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hA
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hD hu
  have hi : (↑u⁻¹ : Matrix X X ℝ) = (A t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa only [Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, hi, ← Matrix.nonsing_inv_eq_ringInverse] using h

end SigmaModel.PredMatrices
