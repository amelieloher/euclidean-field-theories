module

public import SigmaModel.Proofs.Del.Assembled.Closed.DelTerminalRemoval
public import SigmaModel.Proofs.Gap.FinalGradient.Proof

/-! `GapFinalGradient.Stmt`: the inputs of `GapFinalGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapFinalGradient.Stmt` without open inputs. -/
theorem GapFinalGradient.proof : GapFinalGradient.Stmt :=
  GapFinalGradient.proof_of
    SigmaModel.DelTerminalRemoval.proof

end SigmaModel
