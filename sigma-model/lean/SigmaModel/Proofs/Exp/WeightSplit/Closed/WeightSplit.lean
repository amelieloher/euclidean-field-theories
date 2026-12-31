module

public import SigmaModel.Proofs.Exp.Integrands.Closed.IntegrandBounded
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.WeightSplit.Proof

/-! `WeightSplit.Stmt`: the inputs of `WeightSplit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WeightSplit.Stmt` without open inputs. -/
theorem WeightSplit.proof : WeightSplit.Stmt :=
  WeightSplit.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.IntegrandBounded.proof

end SigmaModel
