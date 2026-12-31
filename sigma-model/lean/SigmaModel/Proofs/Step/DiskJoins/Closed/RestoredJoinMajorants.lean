module

public import SigmaModel.Proofs.Exp.CoverChanges.Closed.ExpLogDisk
public import SigmaModel.Proofs.Step.ChangeBounds.SiteBounds
public import SigmaModel.Proofs.Step.DiskJoins.Proof

/-! `RestoredJoinMajorants.Stmt`: the inputs of `RestoredJoinMajorants.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestoredJoinMajorants.Stmt` without open inputs. -/
theorem RestoredJoinMajorants.proof : RestoredJoinMajorants.Stmt :=
  RestoredJoinMajorants.proof_of
    SigmaModel.ExpLogDisk.proof
    SigmaModel.ChangeSiteBounds.proof

end SigmaModel
