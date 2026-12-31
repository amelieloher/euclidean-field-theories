module

public import SigmaModel.Proofs.Exp.ProductIdentity.Identity
public import SigmaModel.Proofs.Obs.Valid.LargeScales

/-! `ProductIdentity.Stmt`: the inputs of `ProductIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ProductIdentity.Stmt` without open inputs. -/
theorem ProductIdentity.proof : ProductIdentity.Stmt :=
  ProductIdentity.proof_of
    SigmaModel.LargeScales.proof

end SigmaModel
