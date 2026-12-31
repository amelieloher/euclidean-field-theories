module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.Nominal.Proof

/-! `NominalTerms.Stmt`: the inputs of `NominalTerms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `NominalTerms.Stmt` without open inputs. -/
theorem NominalTerms.proof : NominalTerms.Stmt :=
  NominalTerms.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
