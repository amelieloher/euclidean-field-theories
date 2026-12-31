module

public import SigmaModel.Statements.Count.TerminalIntegrands
public import SigmaModel.Proofs.Count.TerminalEnergy.Proof
public import SigmaModel.Proofs.Count.TerminalCover.Proof
public import SigmaModel.Proofs.Count.TerminalIntegrable.Integrable

/-! # CountTerminalIntegrands (L7104–L7108)
Combine the energy, smooth and cover comparisons with integrability and the cap bound.
-/

public section

namespace SigmaModel

theorem CountTerminalIntegrands.proof : CountTerminalIntegrands.Stmt :=
  countTerminalIntegrands CountTerminalEnergy.proof CountTerminalSmooth.proof
    CountTerminalCover.proof CountTerminalIntegrable.proof CountTerminalCap.proof

end SigmaModel
