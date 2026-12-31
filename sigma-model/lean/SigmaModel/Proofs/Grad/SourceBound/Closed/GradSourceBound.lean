module

public import SigmaModel.Proofs.Grad.Assembled.Closed.GradLocalTaylor
public import SigmaModel.Proofs.Grad.SourceBound.Proof

/-! `GradSourceBound.Stmt`: the inputs of `GradSourceBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradSourceBound.Stmt` without open inputs. -/
theorem GradSourceBound.proof : GradSourceBound.Stmt :=
  GradSourceBound.proof_of
    SigmaModel.GradLocalTaylor.proof

end SigmaModel
