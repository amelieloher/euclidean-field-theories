module

public import SigmaModel.Proofs.Grad.RemainderLocal.Proof
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Proof

/-! `GradTaylorJetsZero.Stmt`: the inputs of `GradTaylorJetsZero.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradTaylorJetsZero.Stmt` without open inputs. -/
theorem GradTaylorJetsZero.proof : GradTaylorJetsZero.Stmt :=
  GradTaylorJetsZero.proof_of
    SigmaModel.GradRemainderLocal.proof

end SigmaModel
