module

public import SigmaModel.Proofs.Stiff.RegularJets.Assembly
public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final

/-! `RegularDerivatives.Stmt`: the inputs of `RegularDerivatives.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularDerivatives.Stmt` without open inputs. -/
theorem RegularDerivatives.proof : RegularDerivatives.Stmt :=
  RegularDerivatives.proof_of
    SigmaModel.RegularPotentialJets.proof

end SigmaModel
