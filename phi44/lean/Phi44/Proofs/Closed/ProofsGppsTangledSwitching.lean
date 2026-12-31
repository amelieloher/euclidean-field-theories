module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Closed.ProofsGppsCurrentExpansion
import Phi44.Proofs.Closed.ProofsGppsLiftWeights
import Phi44.Proofs.Foundations.GPPS.Block
import Phi44.Proofs.Foundations.GPPS.Ising
import Phi44.Proofs.Foundations.GPPS.Switch

/-!
# `Phi44.Proofs.gppsTangledSwitching`

The conditional proof `Phi44.Proofs.gppsTangledSwitching_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSTangledSwitching.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsTangledSwitching : Phi44.GPPSTangledSwitching.Stmt :=
  Phi44.Proofs.gppsTangledSwitching_of
    Phi44.Proofs.gppsCurrentExpansion
    Phi44.Proofs.gppsIsingSwitching_of
    Phi44.Proofs.gppsBlockMoments_of
    Phi44.Proofs.gppsLiftWeights

end
