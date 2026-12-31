module

public import SigmaModel.Proofs.Grad.ChainWeights
public import SigmaModel.Proofs.Grad.IrregularWeights.Closed.GradIrregularWeights
public import SigmaModel.Proofs.Grad.ReferenceWeights.Proof
public import SigmaModel.Proofs.Grad.WeightFold.ReferenceSigma
public import SigmaModel.Proofs.Stiff.PredictionComparison.Proof

/-! `GradChainWeights.Stmt`: the inputs of `GradChainWeights.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradChainWeights.Stmt` without open inputs. -/
theorem GradChainWeights.proof : GradChainWeights.Stmt :=
  GradChainWeights.proof_of
    SigmaModel.GridPredictionComparison.proof
    SigmaModel.GradReferenceWeights.proof
    SigmaModel.GradIrregularWeights.proof
    SigmaModel.GradReferenceSigma.proof

end SigmaModel
