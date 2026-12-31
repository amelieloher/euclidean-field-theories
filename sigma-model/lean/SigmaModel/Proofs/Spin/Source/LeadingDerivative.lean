module

public import SigmaModel.Proofs.Spin.Source.ExpectedLeading

/-!
# Gaussian derivative of the leading harmonic polynomials
L3472, L3489 and L3493–L3498. The free derivative acts by translation
of the mean array, with covariance fixed.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- The directional derivative of a quadratic continuous bilinear form. -/
theorem quadratic_direction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] E →L[ℝ] F) (z h : E) :
    fderiv ℝ (fun x => B x x) z h = B h z + B z h := by
  have H := B.hasFDerivAt.clm_apply (hasFDerivAt_id z)
  change HasFDerivAt (fun x => B x x) _ z at H
  rw [H.fderiv]
  change B z h + B h z = B h z + B z h
  exact add_comm _ _

end SigmaModel.SpinSource
