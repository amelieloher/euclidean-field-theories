module

public import Phi44.Statements.S1314.Source
import Phi44.Proofs.Closed.ProofsAveragedGradients
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsConditionalChainRule
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsLiftGradient
import Phi44.Proofs.Closed.ProofsPredictEqSpinsTo
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSpinsToDomain
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S1314.GaussDom
import Phi44.Proofs.S1314.Source

/-!
# `Phi44.Proofs.predictionBeyondWavelength`

The conditional proof `Phi44.Proofs.predictionBeyondWavelength_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.PredictionBeyondWavelength.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.predictionBeyondWavelength : Phi44.PredictionBeyondWavelength.Stmt :=
  Phi44.Proofs.predictionBeyondWavelength_of
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.predictEqSpinsTo
    Phi44.Proofs.spinsToDomain
    Phi44.Proofs.torusGaussianDomination
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseComparison
    Phi44.Proofs.averagedGradients
    Phi44.Proofs.liftGradient
    Phi44.Proofs.liftLaw
    Phi44.Proofs.conditionalChainRule
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.infraredBound
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination

end
