module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LocalTerms.OldLabels

/-! `OldLabels.Stmt`: the inputs of `OldLabels.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `OldLabels.Stmt` without open inputs. -/
theorem OldLabels.proof : OldLabels.Stmt :=
  OldLabels.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
