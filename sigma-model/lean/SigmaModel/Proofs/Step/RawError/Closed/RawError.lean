module

public import SigmaModel.Proofs.Exp.TorusWeights.Proof
public import SigmaModel.Proofs.Step.Away.LowAway
public import SigmaModel.Proofs.Step.Contraction.Closed.Contract
public import SigmaModel.Proofs.Step.LowMoments.Closed.LowMoments
public import SigmaModel.Proofs.Step.RawError.Assembly

/-! `RawError.Stmt`: the inputs of `RawError.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RawError.Stmt` without open inputs. -/
theorem RawError.proof : RawError.Stmt :=
  RawError.proof_of
    SigmaModel.Contract.proof
    SigmaModel.TorusSelectionIntegral.proof
    SigmaModel.LowMoments.proof
    SigmaModel.LowAway.proof

end SigmaModel
