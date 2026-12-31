module

public import Phi44.Statements.S1011.TwoTori
import Phi44.Proofs.Closed.ProofsConsecutiveLevels
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsJContractionPartI
import Phi44.Proofs.Closed.ProofsQuarticStep
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsStepKernels
import Phi44.Proofs.Closed.ProofsTunedEnergiesPartProfile
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTwoToriSameLevels
import Phi44.Proofs.S1011.Qdiff

/-!
# `Phi44.Proofs.quarticDifference`

The conditional proof `Phi44.Proofs.quarticDifference_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.QuarticDifference.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.quarticDifference : Phi44.QuarticDifference.Stmt :=
  Phi44.Proofs.quarticDifference_of
    Phi44.Proofs.twoToriSameLevels
    Phi44.Proofs.tunedEnergiesPartProfile
    Phi44.Proofs.tunedMass
    Phi44.Proofs.consecutiveLevels
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.quarticStep
    Phi44.Proofs.stepKernels
    Phi44.Proofs.flowCoefficients
    Phi44.Proofs.jContractionPartI
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.flowDomain

end
