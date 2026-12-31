module

public import SigmaModel.Proofs.Exp.Integrands.Closed.IntegrandBounded
public import SigmaModel.Proofs.Exp.WeightMixed.Proof

/-! `WeightMixedDomain.Stmt`: the inputs of `WeightMixedDomain.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WeightMixedDomain.Stmt` without open inputs. -/
theorem WeightMixedDomain.proof : WeightMixedDomain.Stmt :=
  WeightMixedDomain.proof_of
    SigmaModel.IntegrandBounded.proof

end SigmaModel
