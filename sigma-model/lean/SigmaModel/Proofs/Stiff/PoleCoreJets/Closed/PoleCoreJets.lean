module

public import SigmaModel.Proofs.Stiff.PoleCoreJets.Proof
public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Final

/-! `PoleCoreJets.Stmt`: the inputs of `PoleCoreJets.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PoleCoreJets.Stmt` without open inputs. -/
theorem PoleCoreJets.proof : PoleCoreJets.Stmt :=
  PoleCoreJets.proof_of
    SigmaModel.RegularPotentialJets.proof

end SigmaModel
