module

public import SigmaModel.Proofs.Loc.Score.Main
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-! `LocChordScore.Stmt`: the inputs of `LocChordScore.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocChordScore.Stmt` without open inputs. -/
theorem LocChordScore.proof : LocChordScore.Stmt :=
  LocChordScore.proof_of
    SigmaModel.Covariance.proof

end SigmaModel
