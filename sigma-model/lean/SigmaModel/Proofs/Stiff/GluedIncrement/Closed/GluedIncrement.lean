module

public import SigmaModel.Proofs.Stiff.Assembled.Closed.MatchedChangeField
public import SigmaModel.Proofs.Stiff.DiskRepresentation.Proof
public import SigmaModel.Proofs.Stiff.GluedCovariance.Final
public import SigmaModel.Proofs.Stiff.GluedIncrement.Final
public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.Proof

/-! `GluedIncrement.Stmt`: the inputs of `GluedIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GluedIncrement.Stmt` without open inputs. -/
theorem GluedIncrement.proof : GluedIncrement.Stmt :=
  GluedIncrement.proof_of
    SigmaModel.DiskRepresentation.proof
    SigmaModel.GluedCovariance.proof
    SigmaModel.MatchedChangeField.proof
    SigmaModel.MatchedChangeGrid.proof

end SigmaModel
