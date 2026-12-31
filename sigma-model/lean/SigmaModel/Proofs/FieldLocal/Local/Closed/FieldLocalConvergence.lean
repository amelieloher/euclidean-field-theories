module

public import SigmaModel.Proofs.FieldLocal.Local.Convergence
public import SigmaModel.Proofs.Main.Closed.TheoremG

/-! `FieldLocalConvergence.Stmt`: the inputs of `FieldLocalConvergence.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldLocalConvergence.Stmt` without open inputs. -/
theorem FieldLocalConvergence.proof : FieldLocalConvergence.Stmt :=
  FieldLocalConvergence.proof_of
    SigmaModel.TheoremG.proof

end SigmaModel
