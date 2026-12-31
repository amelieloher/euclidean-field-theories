module

public import Phi44.Statements.S8a.Step
import Phi44.Proofs.Closed.ProofsAdmissibilityPreserved
import Phi44.Proofs.Closed.ProofsEnergyExpansion
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianStepTerms
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsJContractionPartI
import Phi44.Proofs.Closed.ProofsJContractionPartII
import Phi44.Proofs.Closed.ProofsOneStepPartA
import Phi44.Proofs.Closed.ProofsOneStepPartB
import Phi44.Proofs.Closed.ProofsPerturbationCumulants
import Phi44.Proofs.Closed.ProofsQuarticStep
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsStepKernels
import Phi44.Proofs.S8a.StepCCont

/-!
# `Phi44.Proofs.oneStepPartC`

The conditional proof `Phi44.Proofs.oneStepPartC_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OneStep.partC.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oneStepPartC : Phi44.OneStep.partC.Stmt :=
  Phi44.Proofs.oneStepPartC_of
    Phi44.Proofs.oneStepPartA
    Phi44.Proofs.quarticStep
    Phi44.Proofs.jContractionPartI
    Phi44.Proofs.jContractionPartII
    Phi44.Proofs.oneStepPartB
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.perturbationCumulants
    Phi44.Proofs.gaussianStepTerms
    Phi44.Proofs.energyExpansion
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.stepKernels
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.admissibilityPreserved

end
