module

public import SigmaModel.Proofs.Exp.LargeStep.Scales
public import SigmaModel.Proofs.Obs.Valid.LargeScales

/-! `LargeStep.Stmt`: the inputs of `LargeStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LargeStep.Stmt` without open inputs. -/
theorem LargeStep.proof : LargeStep.Stmt :=
  LargeStep.proof_of
    SigmaModel.LargeScales.proof

end SigmaModel
