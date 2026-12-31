module

public import Phi44.Statements.S9.CriticalFlow
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsFittedEquation
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsOneStep
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.S7.EntryClosed
import Phi44.Proofs.S9.Flow

/-!
# `Phi44.Proofs.criticalFlow`

The conditional proof `Phi44.Proofs.criticalFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalFlow.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalFlow : Phi44.CriticalFlow.Stmt :=
  Phi44.Proofs.criticalFlow_of
    Phi44.Proofs.tunedTori
    Phi44.Proofs.tunedMass
    Phi44.Proofs.oneStep
    Phi44.Proofs.flowCoefficients
    Phi44.Proofs.fittedEquation
    Phi44.Proofs.firstEnergyAdmissible
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.flowExports
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.flowDomain

end
