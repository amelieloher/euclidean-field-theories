module

public import SigmaModel.Proofs.Stiff.MatchedEnergy.Assembly

/-! The matched energies of a step (P2:L2800–2817) from their parts. -/

public section

namespace SigmaModel

theorem ObservationMatchedEnergy.proof_of
    (hM : MatchRestriction.Stmt)
    (hB : BlockIncrement.Stmt) :
    ObservationMatchedEnergy.Stmt :=
  MatchedEnergyParts.observationMatchedEnergy_of hM hB

end SigmaModel
