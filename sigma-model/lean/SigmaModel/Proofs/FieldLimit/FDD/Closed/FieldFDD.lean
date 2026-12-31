module

public import SigmaModel.Proofs.FieldLimit.Coupling.Closed.FieldCoupling
public import SigmaModel.Proofs.FieldLimit.FDD.Proof

/-! `FieldFDD.Stmt`: the inputs of `FieldFDD.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldFDD.Stmt` without open inputs. -/
theorem FieldFDD.proof : FieldFDD.Stmt :=
  FieldFDD.proof_of
    SigmaModel.FieldCoupling.proof

end SigmaModel
