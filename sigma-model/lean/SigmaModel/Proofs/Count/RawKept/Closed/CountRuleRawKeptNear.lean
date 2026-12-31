module

public import SigmaModel.Proofs.Count.RawKept.Proof
public import SigmaModel.Proofs.Exp.Translation.Proof
public import SigmaModel.Proofs.Exp.WeightFactor.Proof
public import SigmaModel.Proofs.Exp.WeightLaw.Closed.WeightLawContinuity

/-! `CountRuleRawKeptNear.Stmt`: the inputs of `CountRuleRawKeptNear.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRuleRawKeptNear.Stmt` without open inputs. -/
theorem CountRuleRawKeptNear.proof : CountRuleRawKeptNear.Stmt :=
  CountRuleRawKeptNear.proof_of
    SigmaModel.WeightLawContinuity.proof
    SigmaModel.WeightFactorContinuity.proof
    SigmaModel.WeightTranslation.proof

end SigmaModel
