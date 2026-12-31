module

public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.RestoreExponent.Proof
public import SigmaModel.Proofs.Step.UnitBonds.Closed.RawCovariance

/-! `RestoreExponent.Stmt`: the inputs of `RestoreExponent.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestoreExponent.Stmt` without open inputs. -/
theorem RestoreExponent.proof : RestoreExponent.Stmt :=
  RestoreExponent.proof_of
    SigmaModel.RawCovariance.proof
    SigmaModel.EnergyTerms.proof

end SigmaModel
