module

public import SigmaModel.Proofs.Exp.Integral.Assembly
public import SigmaModel.Proofs.Exp.Integral.Closed.SelectionIntegralMember
public import SigmaModel.Proofs.Exp.IntegralBase.Closed.SelectionIntegralBase
public import SigmaModel.Proofs.Exp.LocalTerms.Closed.SingleLabels

/-! `SelectionIntegral.Stmt`: the inputs of `SelectionIntegral.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SelectionIntegral.Stmt` without open inputs. -/
theorem SelectionIntegral.proof : SelectionIntegral.Stmt :=
  SelectionIntegral.proof_of
    SigmaModel.SelectionIntegralBase.proof
    SigmaModel.SelectionIntegralMember.proof
    SigmaModel.SingleLabels.proof

end SigmaModel
