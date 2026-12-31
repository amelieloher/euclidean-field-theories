module

public import SigmaModel.Proofs.Exp.Failure.Closed.FailureBound
public import SigmaModel.Proofs.Exp.Integral.Member
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MarkedValue.Closed.MarkedValue

/-! `SelectionIntegralMember.Stmt`: the inputs of `SelectionIntegralMember.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SelectionIntegralMember.Stmt` without open inputs. -/
theorem SelectionIntegralMember.proof : SelectionIntegralMember.Stmt :=
  SelectionIntegralMember.proof_of
    SigmaModel.MarkedValue.proof
    SigmaModel.FailureBound.proof
    SigmaModel.LargeStep.proof

end SigmaModel
