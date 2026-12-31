module

public import SigmaModel.Proofs.Step.LowExpansion.LowExpansion
public import SigmaModel.Proofs.Step.LowMoments.Assembly
public import SigmaModel.Proofs.Step.WindowMoments.Closed.LowWindowComparison

/-! `LowMoments.Stmt`: the inputs of `LowMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LowMoments.Stmt` without open inputs. -/
theorem LowMoments.proof : LowMoments.Stmt :=
  LowMoments.proof_of
    SigmaModel.LowWindowComparison.proof
    SigmaModel.LowExpansion.proof

end SigmaModel
