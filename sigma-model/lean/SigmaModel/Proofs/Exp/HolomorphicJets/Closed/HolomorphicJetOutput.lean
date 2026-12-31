module

public import SigmaModel.Proofs.Exp.Components.Closed.SelectionsLocal
public import SigmaModel.Proofs.Exp.HolomorphicJets.Proof
public import SigmaModel.Proofs.Exp.Integral.Closed.SelectionBound
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.Walks.Closed.MatrixWalkConvergence

/-! `HolomorphicJetOutput.Stmt`: the inputs of `HolomorphicJetOutput.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HolomorphicJetOutput.Stmt` without open inputs. -/
theorem HolomorphicJetOutput.proof : HolomorphicJetOutput.Stmt :=
  HolomorphicJetOutput.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.MatrixWalkConvergence.proof
    SigmaModel.SelectionsLocal.proof
    SigmaModel.SelectionBound.proof

end SigmaModel
