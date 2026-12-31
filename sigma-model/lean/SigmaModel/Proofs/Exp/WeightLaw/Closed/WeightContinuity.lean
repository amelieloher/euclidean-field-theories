module

public import SigmaModel.Proofs.Exp.WeightFactor.Proof
public import SigmaModel.Proofs.Exp.WeightLaw.Closed.WeightLawContinuity
public import SigmaModel.Proofs.Exp.WeightLaw.Continuity
public import SigmaModel.Proofs.Exp.WeightMixed.Closed.WeightMixedDomain

/-! `WeightContinuity.Stmt`: the inputs of `WeightContinuity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WeightContinuity.Stmt` without open inputs. -/
theorem WeightContinuity.proof : WeightContinuity.Stmt :=
  WeightContinuity.proof_of
    SigmaModel.WeightMixedDomain.proof
    SigmaModel.WeightLawContinuity.proof
    SigmaModel.WeightFactorContinuity.proof

end SigmaModel
