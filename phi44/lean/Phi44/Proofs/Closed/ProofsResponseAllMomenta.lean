module

public import Phi44.Statements.S1314.Source
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsShortWaves
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1314.AllWaves

/-!
# `Phi44.Proofs.responseAllMomenta`

The conditional proof `Phi44.Proofs.responseAllMomenta_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ResponseAllMomenta.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.responseAllMomenta : Phi44.ResponseAllMomenta.Stmt :=
  Phi44.Proofs.responseAllMomenta_of
    Phi44.Proofs.shortWaves
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseComparison
    Phi44.Proofs.tunedMass
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination

end
