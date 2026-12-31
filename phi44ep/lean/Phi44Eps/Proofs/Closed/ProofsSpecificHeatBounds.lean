module

public import Phi44Eps.Statements.S1314.GrowthRate
import Phi44Eps.Proofs.Closed.ProofsLossOfMemory
import Phi44Eps.Proofs.Closed.ProofsMassJetAtStart
import Phi44Eps.Proofs.Closed.ProofsResponseAtSources
import Phi44Eps.Proofs.Closed.ProofsSourceFunctionals
import Phi44Eps.Proofs.S1314.SpecificHeat.Main

/-!
# `Phi44Eps.Proofs.specificHeatBounds`

The conditional proof `Phi44Eps.Proofs.specificHeatBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.SpecificHeatBounds.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.specificHeatBounds : Phi44Eps.SpecificHeatBounds.Stmt :=
  Phi44Eps.Proofs.specificHeatBounds_of
    Phi44Eps.Proofs.lossOfMemory
    Phi44Eps.Proofs.sourceFunctionals
    Phi44Eps.Proofs.massJetAtStart
    Phi44Eps.Proofs.responseAtSources

end
