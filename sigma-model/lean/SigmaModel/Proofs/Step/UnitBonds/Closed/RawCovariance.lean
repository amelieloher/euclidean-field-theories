module

public import SigmaModel.Proofs.Exp.OutputSymmetry.Closed.OutputSymmetry
public import SigmaModel.Proofs.Step.UnitBonds.Covariance

/-! `RawCovariance.Stmt`: the inputs of `RawCovariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RawCovariance.Stmt` without open inputs. -/
theorem RawCovariance.proof : RawCovariance.Stmt :=
  RawCovariance.proof_of
    SigmaModel.OutputSymmetry.proof

end SigmaModel
