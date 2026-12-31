module

public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! `WeightLocal.Stmt`: the inputs of `WeightLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WeightLocal.Stmt` without open inputs. -/
theorem WeightLocal.proof : WeightLocal.Stmt :=
  WeightLocal.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
