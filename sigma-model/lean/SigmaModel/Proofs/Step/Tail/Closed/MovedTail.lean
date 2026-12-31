module

public import SigmaModel.Proofs.Obs.Valid.LargeScales
public import SigmaModel.Proofs.Step.Tail.MovedTail

/-! `MovedTail.Stmt`: the inputs of `MovedTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MovedTail.Stmt` without open inputs. -/
theorem MovedTail.proof : MovedTail.Stmt :=
  MovedTail.proof_of
    SigmaModel.LargeScales.proof

end SigmaModel
