module

public import SigmaModel.Proofs.Stiff.RegularAgreement.Reduction

/-! Agreement of the jets of the regular step (P2:L2679–2694), from the locality of its output. -/

public section

namespace SigmaModel

theorem RegularAgreementEstimate.proof_of (hloc : RegularOutputLocality.Stmt)
    (hI : ConditionalInterpolation.Stmt) (h9 : RegularNinthDerivative.Stmt) :
    RegularAgreementEstimate.Stmt :=
  RegularAgreement.of_outputLocality hloc hI h9

end SigmaModel
