module

public import SigmaModel.Proofs.Exp.Components.Closed.WeightLocal
public import SigmaModel.Proofs.Exp.Failure.Closed.FailureBound
public import SigmaModel.Proofs.Exp.IntegralBase.Proof
public import SigmaModel.Proofs.Exp.Integrands.Closed.IntegrandBounded
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MarkedJet.Closed.MarkedJet
public import SigmaModel.Proofs.Exp.TransferBound.Closed.DensityTransfer

/-! `SelectionIntegralBase.Stmt`: the inputs of `SelectionIntegralBase.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SelectionIntegralBase.Stmt` without open inputs. -/
theorem SelectionIntegralBase.proof : SelectionIntegralBase.Stmt :=
  SelectionIntegralBase.proof_of
    SigmaModel.DensityTransfer.proof
    SigmaModel.MarkedJet.proof
    SigmaModel.FailureBound.proof
    SigmaModel.LargeStep.proof
    SigmaModel.WeightLocal.proof
    SigmaModel.IntegrandBounded.proof

end SigmaModel
