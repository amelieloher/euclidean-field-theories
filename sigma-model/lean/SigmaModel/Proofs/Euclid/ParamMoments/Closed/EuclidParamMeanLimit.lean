module

public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.ParamFlow.Duhamel
public import SigmaModel.Proofs.Euclid.ParamMoments.MeanLimit

/-! `EuclidParamMeanLimit.Stmt`: the inputs of `EuclidParamMeanLimit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidParamMeanLimit.Stmt` without open inputs. -/
theorem EuclidParamMeanLimit.proof : EuclidParamMeanLimit.Stmt :=
  EuclidParamMeanLimit.proof_of
    SigmaModel.EuclidFlowInvariant.proof
    SigmaModel.EuclidParamDuhamel.proof

end SigmaModel
