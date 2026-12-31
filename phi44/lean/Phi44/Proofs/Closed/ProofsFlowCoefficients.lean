module

public import Phi44.Statements.S8b.Coefficients
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.Closed.ProofsConsecutiveLevels
import Phi44.Proofs.Closed.ProofsConsecutiveLevelsOnZ4
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceOnZ4
import Phi44.Proofs.Closed.ProofsGaussianStepTerms
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Closed.ProofsReferenceKernelsFourierSeries
import Phi44.Proofs.Closed.ProofsReferenceKernelsMassDerivative
import Phi44.Proofs.Closed.ProofsReferenceKernelsMassDerivativePeriodized
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Closed.ProofsReferenceTotalsOnZ4
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsStepKernels
import Phi44.Proofs.Closed.ProofsStepKernelsOnZ4
import Phi44.Proofs.Foundations.Fnd.Walk.Green
import Phi44.Proofs.Foundations.S7.RefZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.P1.Green
import Phi44.Proofs.S8a.Annulus
import Phi44.Proofs.S8b.Coef

/-!
# `Phi44.Proofs.flowCoefficients`

The conditional proof `Phi44.Proofs.flowCoefficients_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FlowCoefficients.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.flowCoefficients : Phi44.FlowCoefficients.Stmt :=
  Phi44.Proofs.flowCoefficients_of
    Phi44.Proofs.gaussianStepTerms
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceTotalsOnZ4
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.stepKernels
    Phi44.Proofs.stepKernelsOnZ4
    Phi44.Proofs.referenceKernelsFourierSeries
    Phi44.Proofs.referenceKernelsMassDerivative
    Phi44.Proofs.referenceKernelsMassDerivativePeriodized
    Phi44.Proofs.coefficientAnnulus
    Phi44.Proofs.latticeGreenAsymptotics
    Phi44.Proofs.latticeGreenFunction
    Phi44.Proofs.consecutiveLevels
    Phi44.Proofs.consecutiveLevelsOnZ4
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceOnZ4
    Phi44.Proofs.Closed.referenceZ4Limit
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainOnZ4
    Phi44.Proofs.referenceChainCompose

end
