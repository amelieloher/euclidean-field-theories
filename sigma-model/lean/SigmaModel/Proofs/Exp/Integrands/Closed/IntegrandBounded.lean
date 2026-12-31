module

public import SigmaModel.Proofs.Exp.Integrands.Proof
public import SigmaModel.Proofs.Exp.Walks.Closed.MatrixWalkConvergence

/-! `IntegrandBounded.Stmt`: the inputs of `IntegrandBounded.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `IntegrandBounded.Stmt` without open inputs. -/
theorem IntegrandBounded.proof : IntegrandBounded.Stmt :=
  IntegrandBounded.proof_of
    SigmaModel.MatrixWalkConvergence.proof

end SigmaModel
