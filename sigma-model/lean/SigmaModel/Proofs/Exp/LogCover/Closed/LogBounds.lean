module

public import SigmaModel.Proofs.Exp.LogCover.Proof
public import SigmaModel.Proofs.Exp.LogSmooth.Proof

/-! `LogBounds.Stmt`: the inputs of `LogBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LogBounds.Stmt` without open inputs. -/
theorem LogBounds.proof : LogBounds.Stmt :=
  LogBounds.proof_of
    SigmaModel.LogSmoothBounds.proof

end SigmaModel
