module

public import SigmaModel.Statements.Count.Assembly
public import SigmaModel.Proofs.Count.Terminal.Integrands
public import SigmaModel.Proofs.Count.RunRecursion.Runs
public import SigmaModel.Proofs.Count.TerminalIntegrable.Mass
public import SigmaModel.Proofs.Count.RotationBasis.Basis

/-! # CountRotationTerminal and CountRotation (L7043–L7050, L7094–L7111)
The finite-depth assembly gives the inclined comparison. The basis change gives
the shifted rectangle.
-/

public section

namespace SigmaModel

theorem CountRotationTerminal.proof_of (hCommon : CountCommon.Stmt)
    (hContinuity : CountRotationContinuity.Stmt) : CountRotationTerminal.Stmt :=
  countRotationTerminal hCommon CountRuns.proof hContinuity CountTerminalIntegrands.proof
    CountTerminalMass.proof

theorem CountRotation.proof_of (hCommon : CountCommon.Stmt)
    (hContinuity : CountRotationContinuity.Stmt) : CountRotation.Stmt :=
  assembleCountRotation (CountRotationTerminal.proof_of hCommon hContinuity)
    CountRotationBasis.proof

end SigmaModel
