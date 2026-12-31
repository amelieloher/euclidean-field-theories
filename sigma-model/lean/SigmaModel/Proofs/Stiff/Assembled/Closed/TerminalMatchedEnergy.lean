module

public import SigmaModel.Proofs.Stiff.Assembled.TerminalMatchedEnergy
public import SigmaModel.Proofs.Stiff.MatchRestriction.Proof

/-! `TerminalMatchedEnergy.Stmt`: the inputs of `TerminalMatchedEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TerminalMatchedEnergy.Stmt` without open inputs. -/
theorem TerminalMatchedEnergy.proof : TerminalMatchedEnergy.Stmt :=
  TerminalMatchedEnergy.proof_of
    SigmaModel.MatchRestriction.proof

end SigmaModel
