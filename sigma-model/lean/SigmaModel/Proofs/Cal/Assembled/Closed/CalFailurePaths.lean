module

public import SigmaModel.Proofs.Cal.Assembled.CalFailurePaths
public import SigmaModel.Proofs.Cal.PathBound.Closed.CalPathBound
public import SigmaModel.Proofs.Cal.Simulator.Proof
public import SigmaModel.Proofs.Cal.Spread.Proof

/-! `CalFailurePaths.Stmt`: the inputs of `CalFailurePaths.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalFailurePaths.Stmt` without open inputs. -/
theorem CalFailurePaths.proof : CalFailurePaths.Stmt :=
  CalFailurePaths.proof_of
    SigmaModel.CalSimulator.proof
    SigmaModel.CalSpread.proof
    SigmaModel.CalPathBound.proof

end SigmaModel
