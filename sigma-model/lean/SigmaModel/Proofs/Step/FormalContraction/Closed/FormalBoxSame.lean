module

public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.FormalContraction.Box

/-! `FormalBoxSame.Stmt`: the inputs of `FormalBoxSame.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FormalBoxSame.Stmt` without open inputs. -/
theorem FormalBoxSame.proof : FormalBoxSame.Stmt :=
  FormalBoxSame.proof_of
    SigmaModel.FormalBounds.proof

end SigmaModel
