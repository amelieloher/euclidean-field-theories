module

public import SigmaModel.Statements.FieldLocal.Assembly
public import SigmaModel.Proofs.FieldLocal.Local.Exhaustion
public import SigmaModel.Proofs.FieldLocal.Local.CutoffMap
public import SigmaModel.Proofs.FieldLocal.Local.Closed
public import SigmaModel.Proofs.FieldLocal.Local.Identification
public import SigmaModel.Proofs.FieldLocal.Local.Topology
public import SigmaModel.Proofs.FieldLocal.Local.Versions
public import SigmaModel.Proofs.FieldLocal.Local.SpinPaths

/-!
# `FieldLocalConvergence` (L515–L522, L8308–L8314)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

theorem FieldLocalConvergence.proof_of (theoremG : TheoremG.Stmt) :
    FieldLocalConvergence.Stmt :=
  assembleFieldLocalConvergence theoremG FieldCutoffExhaustion.proof FieldLocalSpinPaths.proof
    FieldLocalVersions.proof FieldLocalTopology.proof

end SigmaModel
