module

public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.ParamFlow.Duhamel
public import SigmaModel.Proofs.Euclid.ParamMoments.Closed.EuclidParamUniformMoments
public import SigmaModel.Proofs.Euclid.Recursion.RootEstimate

/-! `EuclidRootEstimate.Stmt`: the inputs of `EuclidRootEstimate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidRootEstimate.Stmt` without open inputs. -/
theorem EuclidRootEstimate.proof : EuclidRootEstimate.Stmt :=
  EuclidRootEstimate.proof_of
    SigmaModel.EuclidFlowInvariant.proof
    SigmaModel.EuclidParamDuhamel.proof
    SigmaModel.EuclidParamUniformMoments.proof

end SigmaModel
