module

public import SigmaModel.Proofs.Grad.ResponseNorm.Proof
public import SigmaModel.Proofs.Grad.SourceBound.Closed.GradSourceBound

/-! `GradResponseNorm.Stmt`: the inputs of `GradResponseNorm.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradResponseNorm.Stmt` without open inputs. -/
theorem GradResponseNorm.proof : GradResponseNorm.Stmt :=
  GradResponseNorm.proof_of
    SigmaModel.GradSourceBound.proof

end SigmaModel
