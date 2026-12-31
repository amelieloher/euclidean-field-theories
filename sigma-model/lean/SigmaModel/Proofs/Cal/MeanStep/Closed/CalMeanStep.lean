module

public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.MeanStep.Proof

/-! `CalMeanStep.Stmt`: the inputs of `CalMeanStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalMeanStep.Stmt` without open inputs. -/
theorem CalMeanStep.proof : CalMeanStep.Stmt :=
  CalMeanStep.proof_of
    SigmaModel.CalBonds.proof

end SigmaModel
