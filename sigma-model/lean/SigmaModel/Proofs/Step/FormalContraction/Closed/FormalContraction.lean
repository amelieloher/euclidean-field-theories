module

public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.FormalContraction.Contraction

/-! `FormalContraction.Stmt`: the inputs of `FormalContraction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FormalContraction.Stmt` without open inputs. -/
theorem FormalContraction.proof : FormalContraction.Stmt :=
  FormalContraction.proof_of
    SigmaModel.FormalBounds.proof

end SigmaModel
