module

public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Exp.WindowDomain.Convergence

/-! `WindowWalkConvergence.Stmt`: the inputs of `WindowWalkConvergence.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WindowWalkConvergence.Stmt` without open inputs. -/
theorem WindowWalkConvergence.proof : WindowWalkConvergence.Stmt :=
  WindowWalkConvergence.proof_of
    SigmaModel.PrecisionAt.proof

end SigmaModel
