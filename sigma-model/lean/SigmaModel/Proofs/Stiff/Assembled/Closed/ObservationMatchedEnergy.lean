module

public import SigmaModel.Proofs.Stiff.Assembled.ObservationMatchedEnergy
public import SigmaModel.Proofs.Stiff.BlockIncrement.Closed.BlockIncrement
public import SigmaModel.Proofs.Stiff.MatchRestriction.Proof

/-! `ObservationMatchedEnergy.Stmt`: the inputs of `ObservationMatchedEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ObservationMatchedEnergy.Stmt` without open inputs. -/
theorem ObservationMatchedEnergy.proof : ObservationMatchedEnergy.Stmt :=
  ObservationMatchedEnergy.proof_of
    SigmaModel.MatchRestriction.proof
    SigmaModel.BlockIncrement.proof

end SigmaModel
