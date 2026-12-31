module

public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Proofs.Drift.Phi.Grid

/-!
# RegularSetupExists

Paper L327–364, L2141–2172 and L2635–2678.
Assemble the regular tower, formal box, drift rate and ordinary run with the
proved grid calculus, no-exit and comparison estimates.
-/

public section

namespace SigmaModel

theorem RegularSetupExists.proof_of (hTower : OrdinaryTower.Stmt)
    (hBox : FormalBox.Stmt) (hRate : DriftRate.Stmt)
    (hRun : OrdinaryRun.Stmt) : RegularSetupExists.Stmt :=
  regularSetup_assembly hTower hBox hRate hRun
    DriftNoExit.proof DriftGridComparison.proof DriftGridCalculus.proof

end SigmaModel
