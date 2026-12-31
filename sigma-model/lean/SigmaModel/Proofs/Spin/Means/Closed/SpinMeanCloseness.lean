module

public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanAxisMoments
public import SigmaModel.Proofs.Spin.Means.Closeness

/-! `SpinMeanCloseness.Stmt`: the inputs of `SpinMeanCloseness.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinMeanCloseness.Stmt` without open inputs. -/
theorem SpinMeanCloseness.proof : SpinMeanCloseness.Stmt :=
  SpinMeanCloseness.proof_of
    SigmaModel.SpinMeanAxisMoments.proof

end SigmaModel
