module

public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.MeanStep.Ratio

/-! `CalRatioBound.Stmt`: the inputs of `CalRatioBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalRatioBound.Stmt` without open inputs. -/
theorem CalRatioBound.proof : CalRatioBound.Stmt :=
  CalRatioBound.proof_of
    SigmaModel.CalBonds.proof

end SigmaModel
