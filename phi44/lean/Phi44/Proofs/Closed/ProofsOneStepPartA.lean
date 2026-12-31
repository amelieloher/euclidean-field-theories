module

public import Phi44.Statements.S8a.Step
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsFittedEquation
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianStepTerms
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJContractionPartI
import Phi44.Proofs.Closed.ProofsJContractionPartII
import Phi44.Proofs.Closed.ProofsPerturbationCumulants
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartEnergy
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsStepKernels
import Phi44.Proofs.S8a.StepA

/-!
# `Phi44.Proofs.oneStepPartA`

The conditional proof `Phi44.Proofs.oneStepPartA_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OneStep.partA.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oneStepPartA : Phi44.OneStep.partA.Stmt :=
  Phi44.Proofs.oneStepPartA_of
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.perturbationCumulants
    Phi44.Proofs.jContractionPartI
    Phi44.Proofs.jContractionPartII
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.gaussianStepTerms
    Phi44.Proofs.fittedEquation
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceTotalsPartEnergy
    Phi44.Proofs.stepKernels
    Phi44.Proofs.gaussianReference

end
