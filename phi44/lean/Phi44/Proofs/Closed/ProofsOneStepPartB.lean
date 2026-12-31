module

public import Phi44.Statements.S8a.Step
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianStepTerms
import Phi44.Proofs.Closed.ProofsInterpolatedStep
import Phi44.Proofs.Closed.ProofsOneStepPartA
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsStepKernels
import Phi44.Proofs.S8a.StepB

/-!
# `Phi44.Proofs.oneStepPartB`

The conditional proof `Phi44.Proofs.oneStepPartB_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OneStep.partB.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oneStepPartB : Phi44.OneStep.partB.Stmt :=
  Phi44.Proofs.oneStepPartB_of
    Phi44.Proofs.oneStepPartA
    Phi44.Proofs.interpolatedStep
    Phi44.Proofs.gaussianStepTerms
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.stepKernels
    Phi44.Proofs.gaussianReference

end
