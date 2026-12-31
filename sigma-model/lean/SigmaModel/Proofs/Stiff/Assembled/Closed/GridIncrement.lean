module

public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Stiff.Assembled.GridIncrement
public import SigmaModel.Proofs.Stiff.GluedIncrement.Closed.GluedIncrement

/-! `GridIncrement.Stmt`: the inputs of `GridIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GridIncrement.Stmt` without open inputs. -/
theorem GridIncrement.proof : GridIncrement.Stmt :=
  GridIncrement.proof_of
    SigmaModel.CompactPassProfileExists.proof
    SigmaModel.GluedIncrement.proof

end SigmaModel
