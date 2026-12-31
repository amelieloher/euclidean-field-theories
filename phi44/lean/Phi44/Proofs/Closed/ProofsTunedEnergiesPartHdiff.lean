module

public import Phi44.Statements.S1011.TunedEnergies
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsTunedEnergiesPartProfile
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1011.Energy

/-!
# `Phi44.Proofs.tunedEnergiesPartHdiff`

The conditional proof `Phi44.Proofs.tunedEnergiesPartHdiff_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TunedEnergies.partHdiff.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.tunedEnergiesPartHdiff : Phi44.TunedEnergies.partHdiff.Stmt :=
  Phi44.Proofs.tunedEnergiesPartHdiff_of
    Phi44.Proofs.tunedEnergiesPartProfile
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.tunedMass
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.flowDomain

end
