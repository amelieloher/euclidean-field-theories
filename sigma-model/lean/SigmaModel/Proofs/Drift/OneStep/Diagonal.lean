module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionDifference
public import SigmaModel.Proofs.Drift.OneStep.Pullback

/-!
# Exact quartic and sextic diagonals at fixed prediction

L2385 and L2396. The first correction is linear in the quartic input
after taking four external derivatives. At a fixed quartic input, the
second correction is linear in the sextic after taking six derivatives.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

private theorem difference_of_predicted_terms {d m : ℕ} {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (P : Matrix X Y ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (T : DriftTensor d X m)
    (hT : ∀ J, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, T J w = A w)
    (hSym : ∀ J w (p : Equiv.Perm (Fin m)), T (J ∘ p) (w ∘ p) = T J w)
    (f g : (Y → Amb d) → ℝ) (hf : ContDiffAt ℝ m f 0) (hg : ContDiffAt ℝ m g 0)
    (h : ∀ v, f v - g v =
      ∫ z, T.diag (correctionField P v z) / m.factorial ∂Bg.gaussianCoords 0 S)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative f I w - driftDerivative g I w = driftTensorPrediction P T I w := by
  have he : f - g = fun v : Y → Amb d =>
      (∫ z, T.diag (fun x => (∑ y, P x y • v y) + noiseField z x)
        ∂Bg.gaussianCoords 0 S) / m.factorial := by
    funext v
    change f v - g v = _
    rw [h v, integral_div]
    apply congrArg (fun b : ℝ => b / (m.factorial : ℝ))
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    congr 1
  rw [← finite_gaussian_prediction_jet P S T hT hSym I w, ← he]
  unfold driftDerivative
  rw [iteratedFDeriv_sub_apply hf hg]; rfl

/-- The fixed-covariance quartic difference is exactly its prediction. -/
theorem quartic_correction_diagonal {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Q : Matrix Y X ℝ) (T T' : DriftTensors d X)
    (C : Matrix X X ℝ)
    (hT : ∀ J, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T.F - T'.F) J w = A w)
    (hSym : ∀ J w (p : Equiv.Perm (Fin 4)),
      (T.F - T'.F) (J ∘ p) (w ∘ p) = (T.F - T'.F) J w)
    (hf : ContDiffAt ℝ 4 (fun v => (driftGaussianTerms Q T C v).1) 0)
    (hg : ContDiffAt ℝ 4 (fun v => (driftGaussianTerms Q T' C v).1) 0)
    (hInt : ∀ v, Integrable (fun z => (driftActionTerms Q T (correctionField (C * Qᵀ) v z) v).1)
      (Bg.gaussianCoords 0 (correctionCovariance C)))
    (hInt' : ∀ v, Integrable (fun z => (driftActionTerms Q T' (correctionField (C * Qᵀ) v z) v).1)
      (Bg.gaussianCoords 0 (correctionCovariance C)))
    (I : Fin 4 → Y) (w : Fin 4 → Amb d) :
    driftDerivative (fun v => (driftGaussianTerms Q T C v).1) I w -
      driftDerivative (fun v => (driftGaussianTerms Q T' C v).1) I w =
        driftTensorPrediction (C * Qᵀ) (T.F - T'.F) I w := by
  refine difference_of_predicted_terms (C * Qᵀ) (correctionCovariance C) (T.F - T'.F)
    hT hSym _ _ hf hg (fun v => ?_) I w
  simpa [Nat.factorial] using gaussian_first_sub Q T T' C v (hInt v) (hInt' v)

/-- The fixed-covariance sextic difference at a common quartic is exactly its prediction. -/
theorem sextic_correction_diagonal {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Q : Matrix Y X ℝ) (T T' : DriftTensors d X)
    (C : Matrix X X ℝ) (hF : T.F = T'.F)
    (hT : ∀ J, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T.G - T'.G) J w = A w)
    (hSym : ∀ J w (p : Equiv.Perm (Fin 6)),
      (T.G - T'.G) (J ∘ p) (w ∘ p) = (T.G - T'.G) J w)
    (hf : ContDiffAt ℝ 6 (fun v => (driftGaussianTerms Q T C v).2) 0)
    (hg : ContDiffAt ℝ 6 (fun v => (driftGaussianTerms Q T' C v).2) 0)
    (hInt : ∀ v, Integrable (fun z => (driftActionTerms Q T (correctionField (C * Qᵀ) v z) v).2)
      (Bg.gaussianCoords 0 (correctionCovariance C)))
    (hInt' : ∀ v, Integrable (fun z => (driftActionTerms Q T' (correctionField (C * Qᵀ) v z) v).2)
      (Bg.gaussianCoords 0 (correctionCovariance C)))
    (I : Fin 6 → Y) (w : Fin 6 → Amb d) :
    driftDerivative (fun v => (driftGaussianTerms Q T C v).2) I w -
      driftDerivative (fun v => (driftGaussianTerms Q T' C v).2) I w =
        driftTensorPrediction (C * Qᵀ) (T.G - T'.G) I w := by
  refine difference_of_predicted_terms (C * Qᵀ) (correctionCovariance C) (T.G - T'.G)
    hT hSym _ _ hf hg (fun v => ?_) I w
  simpa [Nat.factorial] using gaussian_second_sub Q T T' C v hF (hInt v) (hInt' v)

end SigmaModel.DriftMapOneStepBounds
