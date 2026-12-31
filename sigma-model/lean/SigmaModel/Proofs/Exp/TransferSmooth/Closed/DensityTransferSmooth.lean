module

public import SigmaModel.Proofs.Exp.TransferSmooth.Proof
public import SigmaModel.Proofs.Obs.Valid.LargeScales

/-! `DensityTransferSmooth.Stmt`: the inputs of `DensityTransferSmooth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DensityTransferSmooth.Stmt` without open inputs. -/
theorem DensityTransferSmooth.proof : DensityTransferSmooth.Stmt :=
  DensityTransferSmooth.proof_of
    SigmaModel.LargeScales.proof

end SigmaModel
