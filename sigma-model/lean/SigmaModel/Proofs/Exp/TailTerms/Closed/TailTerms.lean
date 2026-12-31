module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.TailTerms.Proof

/-! `TailTerms.Stmt`: the inputs of `TailTerms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TailTerms.Stmt` without open inputs. -/
theorem TailTerms.proof : TailTerms.Stmt :=
  TailTerms.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
