module

public import SigmaModel.Proofs.Stiff.Assembled.Closed.RegularOutputLocality
public import SigmaModel.Proofs.Stiff.Assembled.RegularAgreementEstimate
public import SigmaModel.Proofs.Stiff.Interpolation.Closed.ConditionalInterpolation
public import SigmaModel.Proofs.Stiff.NinthDerivative.Main

/-! `RegularAgreementEstimate.Stmt`: the inputs of `RegularAgreementEstimate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularAgreementEstimate.Stmt` without open inputs. -/
theorem RegularAgreementEstimate.proof : RegularAgreementEstimate.Stmt :=
  RegularAgreementEstimate.proof_of
    SigmaModel.RegularOutputLocality.proof
    SigmaModel.ConditionalInterpolation.proof
    SigmaModel.RegularNinthDerivative.proof

end SigmaModel
