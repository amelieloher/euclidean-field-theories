module

public import SigmaModel.Proofs.Loc.FreeMoment.Proof
public import SigmaModel.Proofs.Loc.Score.Closed.LocChordScore
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-! `LocFreeMoment.Stmt`: the inputs of `LocFreeMoment.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocFreeMoment.Stmt` without open inputs. -/
theorem LocFreeMoment.proof : LocFreeMoment.Stmt :=
  LocFreeMoment.proof_of
    SigmaModel.LocChordScore.proof
    SigmaModel.Covariance.proof

end SigmaModel
