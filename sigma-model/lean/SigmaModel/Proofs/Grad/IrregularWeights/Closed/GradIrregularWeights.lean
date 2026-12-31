module

public import SigmaModel.Proofs.Grad.Assembled.Closed.GradWeightStripStep
public import SigmaModel.Proofs.Grad.IrregularWeights.Proof
public import SigmaModel.Proofs.Grad.WeightFold.FoldBounds

/-! `GradIrregularWeights.Stmt`: the inputs of `GradIrregularWeights.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradIrregularWeights.Stmt` without open inputs. -/
theorem GradIrregularWeights.proof : GradIrregularWeights.Stmt :=
  GradIrregularWeights.proof_of
    SigmaModel.GradWeightStripStep.proof
    SigmaModel.GradWeightFoldBounds.proof

end SigmaModel
