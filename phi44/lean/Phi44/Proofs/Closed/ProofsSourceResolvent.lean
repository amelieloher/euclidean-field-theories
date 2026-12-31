module

public import Phi44.Statements.S12.SourceResolvent
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsWavePredictionIntegrable
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.Source

/-!
# `Phi44.Proofs.sourceResolvent`

The conditional proof `Phi44.Proofs.sourceResolvent_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.SourceResolvent.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.sourceResolvent : Phi44.SourceResolvent.Stmt :=
  Phi44.Proofs.sourceResolvent_of
    Phi44.Proofs.flowExports
    Phi44.Proofs.formResolventExistsUnique
    Phi44.Proofs.wavePredictionIntegrable
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowDomain

end
