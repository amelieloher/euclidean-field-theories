module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import Phi44.Proofs.Foundations.GPPS.Expand
import Phi44.Proofs.P1.Gibbs

/-!
# `Phi44.Proofs.gppsCurrentExpansion`

The conditional proof `Phi44.Proofs.gppsCurrentExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSCurrentExpansion.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsCurrentExpansion : Phi44.GPPSCurrentExpansion.Stmt :=
  Phi44.Proofs.gppsCurrentExpansion_of
    Phi44.Proofs.specificationIsProbability

end
