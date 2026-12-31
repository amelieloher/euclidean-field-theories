module

public import SigmaModel.Proofs.Stiff.MatchedEnergy.Assembly

/-! The matched energies at the terminal level (P2:L2800–2817) from their part. -/

public section

namespace SigmaModel

theorem TerminalMatchedEnergy.proof_of
    (hM : MatchRestriction.Stmt) :
    TerminalMatchedEnergy.Stmt :=
  MatchedEnergyParts.terminalMatchedEnergy_of hM

end SigmaModel
