module

public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.ParamFlow.Duhamel
public import SigmaModel.Proofs.Euclid.ParamMoments.Closed.EuclidParamUniformMoments
public import SigmaModel.Proofs.Euclid.Recursion.ResponseMoment

/-! `EuclidResponseMoment.Stmt`: the inputs of `EuclidResponseMoment.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidResponseMoment.Stmt` without open inputs. -/
theorem EuclidResponseMoment.proof : EuclidResponseMoment.Stmt :=
  EuclidResponseMoment.proof_of
    SigmaModel.EuclidFlowInvariant.proof
    SigmaModel.EuclidParamDuhamel.proof
    SigmaModel.EuclidParamUniformMoments.proof

end SigmaModel
