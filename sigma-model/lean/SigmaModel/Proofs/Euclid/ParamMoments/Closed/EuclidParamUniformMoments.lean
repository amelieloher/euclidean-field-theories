module

public import SigmaModel.Proofs.Euclid.Heat.Invariant
public import SigmaModel.Proofs.Euclid.ParamFlow.Duhamel
public import SigmaModel.Proofs.Euclid.ParamMoments.UniformMoments

/-! `EuclidParamUniformMoments.Stmt`: the inputs of `EuclidParamUniformMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `EuclidParamUniformMoments.Stmt` without open inputs. -/
theorem EuclidParamUniformMoments.proof : EuclidParamUniformMoments.Stmt :=
  EuclidParamUniformMoments.proof_of
    SigmaModel.EuclidFlowInvariant.proof
    SigmaModel.EuclidParamDuhamel.proof

end SigmaModel
