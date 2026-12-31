module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.TransferBound.Transfer
public import SigmaModel.Proofs.Exp.TransferSmooth.Closed.DensityTransferSmooth

/-! `DensityTransfer.Stmt`: the inputs of `DensityTransfer.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DensityTransfer.Stmt` without open inputs. -/
theorem DensityTransfer.proof : DensityTransfer.Stmt :=
  DensityTransfer.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.DensityTransferSmooth.proof

end SigmaModel
