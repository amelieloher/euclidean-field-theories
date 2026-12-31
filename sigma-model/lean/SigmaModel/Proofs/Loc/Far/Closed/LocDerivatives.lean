module

public import SigmaModel.Proofs.Loc.Far.Assembly
public import SigmaModel.Proofs.Loc.Near.Near

/-! `LocDerivatives.Stmt`: the inputs of `LocDerivatives.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocDerivatives.Stmt` without open inputs. -/
theorem LocDerivatives.proof : LocDerivatives.Stmt :=
  LocDerivatives.proof_of
    SigmaModel.LocDerivativeNear.proof

end SigmaModel
