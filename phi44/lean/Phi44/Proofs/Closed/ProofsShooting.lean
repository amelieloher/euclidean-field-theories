module

public import Phi44.Statements.S8b.Shooting
import Phi44.Proofs.Closed.ProofsBareMassStep
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFittedEquation
import Phi44.Proofs.Closed.ProofsFlowBareDerivative
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowGaussianAverages
import Phi44.Proofs.Closed.ProofsOneStep
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.Foundations.Fnd.Cumul.Gaussian
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S7.EntryClosed
import Phi44.Proofs.S8b.Shoot

/-!
# `Phi44.Proofs.shooting`

The conditional proof `Phi44.Proofs.shooting_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.Shooting.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.shooting : Phi44.Shooting.Stmt :=
  Phi44.Proofs.shooting_of
    Phi44.Proofs.oneStep
    Phi44.Proofs.bareMassStep
    Phi44.Proofs.flowCoefficients
    Phi44.Proofs.firstEnergyAdmissible
    Phi44.Proofs.fittedEquation
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.firstObservationPosteriorSite
    Phi44.Proofs.jointCumulantHasDerivWithinAtFamily
    Phi44.Proofs.gaussianCumulants
    Phi44.Proofs.flowDomain
    Phi44.Proofs.flowBareDerivative
    Phi44.Proofs.flowGaussianAverages

end
