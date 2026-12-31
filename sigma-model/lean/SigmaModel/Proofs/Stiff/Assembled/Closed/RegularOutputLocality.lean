module

public import SigmaModel.Proofs.Stiff.Assembled.RegularOutputLocality
public import SigmaModel.Proofs.Stiff.PairFreeEnergy.Closed.PairFreeEnergy
public import SigmaModel.Proofs.Stiff.RegularAgreement.Closed.OutputJetLimit
public import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Closed.RegularFreeEnergy

/-! `RegularOutputLocality.Stmt`: the inputs of `RegularOutputLocality.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularOutputLocality.Stmt` without open inputs. -/
theorem RegularOutputLocality.proof : RegularOutputLocality.Stmt :=
  RegularOutputLocality.proof_of
    SigmaModel.PairFreeEnergy.proof
    SigmaModel.RegularFreeEnergy.proof
    SigmaModel.OutputJetLimit.proof

end SigmaModel
