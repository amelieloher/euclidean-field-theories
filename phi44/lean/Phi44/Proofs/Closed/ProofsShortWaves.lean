module

public import Phi44.Statements.S1314.Source
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsPredictionBeyondWavelength
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseStep
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSourceResolvent
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S1314.Short

/-!
# `Phi44.Proofs.shortWaves`

The conditional proof `Phi44.Proofs.shortWaves_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ShortWaves.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.shortWaves : Phi44.ShortWaves.Stmt :=
  Phi44.Proofs.shortWaves_of
    Phi44.Proofs.predictionBeyondWavelength
    Phi44.Proofs.responseStep
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseComparison
    Phi44.Proofs.sourceResolvent
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination
    Phi44.Proofs.formResolventExistsUnique

end
