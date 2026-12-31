module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.TransferBound.Proof

/-! `DensityTransferBound.Stmt`: the inputs of `DensityTransferBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DensityTransferBound.Stmt` without open inputs. -/
theorem DensityTransferBound.proof : DensityTransferBound.Stmt :=
  DensityTransferBound.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
