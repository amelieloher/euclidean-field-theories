module

public import SigmaModel.Proofs.Exp.Components.Closed.SelectionsLocal
public import SigmaModel.Proofs.Exp.Holomorphic.Proof
public import SigmaModel.Proofs.Exp.Integral.Closed.SelectionBound
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.Walks.Closed.MatrixWalkConvergence

/-! `HolomorphicOutput.Stmt`: the inputs of `HolomorphicOutput.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HolomorphicOutput.Stmt` without open inputs. -/
theorem HolomorphicOutput.proof : HolomorphicOutput.Stmt :=
  HolomorphicOutput.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.MatrixWalkConvergence.proof
    SigmaModel.SelectionsLocal.proof
    SigmaModel.SelectionBound.proof

end SigmaModel
