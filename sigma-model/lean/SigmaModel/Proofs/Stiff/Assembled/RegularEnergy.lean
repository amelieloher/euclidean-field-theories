module

public import SigmaModel.Statements.Stiff.RegularAssembly

/-!
# RegularEnergy from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

/-- `RegularEnergy` from its parts. -/
theorem RegularEnergy.proof_of (hO : RegularOutput.Stmt) (hF : RegularFreeEnergy.Stmt)
    (hJ : RegularJetEstimate.Stmt) (hS : RegularSizeEstimate.Stmt)
    (hA : RegularAgreementEstimate.Stmt) : RegularEnergy.Stmt :=
  regularEnergy_of hO hF hJ hS hA

end SigmaModel
