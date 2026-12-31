module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LocalTerms.SingleLabels

/-! `SingleLabels.Stmt`: the inputs of `SingleLabels.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SingleLabels.Stmt` without open inputs. -/
theorem SingleLabels.proof : SingleLabels.Stmt :=
  SingleLabels.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
