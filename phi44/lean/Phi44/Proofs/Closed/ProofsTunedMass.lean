module

public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsOneStep
import Phi44.Proofs.Closed.ProofsShooting
import Phi44.Proofs.S8b.Tune

/-!
# `Phi44.Proofs.tunedMass`

The conditional proof `Phi44.Proofs.tunedMass_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TunedMass.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.tunedMass : Phi44.TunedMass.Stmt :=
  Phi44.Proofs.tunedMass_of
    Phi44.Proofs.shooting
    Phi44.Proofs.oneStep
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.flowCoefficients

end
