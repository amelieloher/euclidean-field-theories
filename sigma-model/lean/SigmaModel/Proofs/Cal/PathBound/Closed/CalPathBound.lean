module

public import SigmaModel.Proofs.Cal.Closed.CalFailureCount
public import SigmaModel.Proofs.Cal.PathBound.Proof

/-! `CalPathBound.Stmt`: the inputs of `CalPathBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalPathBound.Stmt` without open inputs. -/
theorem CalPathBound.proof : CalPathBound.Stmt :=
  CalPathBound.proof_of
    SigmaModel.CalFailureCount.proof

end SigmaModel
