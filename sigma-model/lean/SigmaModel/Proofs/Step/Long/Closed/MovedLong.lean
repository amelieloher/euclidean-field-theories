module

public import SigmaModel.Proofs.Obs.Valid.LargeScales
public import SigmaModel.Proofs.Step.Long.Proof

/-! `MovedLong.Stmt`: the inputs of `MovedLong.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MovedLong.Stmt` without open inputs. -/
theorem MovedLong.proof : MovedLong.Stmt :=
  MovedLong.proof_of
    SigmaModel.LargeScales.proof

end SigmaModel
