module

public import SigmaModel.Proofs.Grad.Assembled.GradWeightStripStep
public import SigmaModel.Proofs.Grad.StripColumns.Proof
public import SigmaModel.Proofs.Grad.StripMass.Fold
public import SigmaModel.Proofs.Grad.StripMass.Mass
public import SigmaModel.Proofs.Grad.StripSigma.AbsolutePrecisionEstimate

/-! `GradWeightStripStep.Stmt`: the inputs of `GradWeightStripStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradWeightStripStep.Stmt` without open inputs. -/
theorem GradWeightStripStep.proof : GradWeightStripStep.Stmt :=
  GradWeightStripStep.proof_of
    SigmaModel.GradStripColumns.proof
    SigmaModel.GradStripMass.proof
    SigmaModel.GradStripSigma.proof
    SigmaModel.GradStripFold.proof

end SigmaModel
