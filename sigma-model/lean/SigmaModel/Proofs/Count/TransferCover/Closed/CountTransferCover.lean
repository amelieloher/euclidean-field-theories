module

public import SigmaModel.Proofs.Count.TransferCover.Proof
public import SigmaModel.Proofs.Step.RawError.Closed.RawError

/-! `CountTransferCover.Stmt`: the inputs of `CountTransferCover.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountTransferCover.Stmt` without open inputs. -/
theorem CountTransferCover.proof : CountTransferCover.Stmt :=
  CountTransferCover.proof_of
    SigmaModel.RawError.proof

end SigmaModel
