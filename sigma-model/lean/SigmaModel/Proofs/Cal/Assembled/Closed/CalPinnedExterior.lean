module

public import SigmaModel.Proofs.Cal.Assembled.CalPinnedExterior
public import SigmaModel.Proofs.Cal.PinnedOneSite.BoundarySum
public import SigmaModel.Proofs.Cal.PinnedOneSite.Main

/-! `CalPinnedExterior.Stmt`: the inputs of `CalPinnedExterior.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalPinnedExterior.Stmt` without open inputs. -/
theorem CalPinnedExterior.proof : CalPinnedExterior.Stmt :=
  CalPinnedExterior.proof_of
    SigmaModel.CalPinnedOneSite.proof
    SigmaModel.CalPinnedBoundarySum.proof

end SigmaModel
