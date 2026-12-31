module

public import Phi44.Statements.S8b.BareMassStep
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFittedEquation
import Phi44.Proofs.Closed.ProofsFlowBareDerivative
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowGaussianAverages
import Phi44.Proofs.Closed.ProofsGaussianStepTerms
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJContractionPartI
import Phi44.Proofs.Closed.ProofsJContractionPartII
import Phi44.Proofs.Closed.ProofsOneStepPartA
import Phi44.Proofs.Closed.ProofsOneStepPartB
import Phi44.Proofs.Closed.ProofsPerturbationCumulants
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartEnergy
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Foundations.Fnd.Cumul.TiltedMean
import Phi44.Proofs.S8b.Zstep

/-!
# `Phi44.Proofs.bareMassStep`

The conditional proof `Phi44.Proofs.bareMassStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BareMassStep.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.bareMassStep : Phi44.BareMassStep.Stmt :=
  Phi44.Proofs.bareMassStep_of
    Phi44.Proofs.fittedEquation
    Phi44.Proofs.oneStepPartA
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.perturbationCumulants
    Phi44.Proofs.jContractionPartI
    Phi44.Proofs.jContractionPartII
    Phi44.Proofs.gaussianStepTerms
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceTotalsPartEnergy
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.flowDomain
    Phi44.Proofs.flowBareDerivative
    Phi44.Proofs.flowGaussianAverages
    Phi44.Proofs.tiltedMeanHasDerivWithinAtFamily
    Phi44.Proofs.oneStepPartB

end
