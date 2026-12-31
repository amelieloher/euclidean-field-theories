module

public import SigmaModel.Proofs.Exp.LogCover.Proof
public import SigmaModel.Proofs.Exp.LogSmooth.Proof

/-! `LogCoverBounds.Stmt`: the inputs of `LogCoverBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LogCoverBounds.Stmt` without open inputs. -/
theorem LogCoverBounds.proof : LogCoverBounds.Stmt :=
  LogCoverBounds.proof_of
    SigmaModel.LogSmoothBounds.proof

end SigmaModel
