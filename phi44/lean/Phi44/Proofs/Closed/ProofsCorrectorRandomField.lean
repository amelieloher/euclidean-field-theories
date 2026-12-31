module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsChainDomination
import Phi44.Proofs.Closed.ProofsCorrector
import Phi44.Proofs.Closed.ProofsCorrectorResponseBridge
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsNoiseScore
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseUpToWavelength
import Phi44.Proofs.Closed.ProofsSpinsToDomain
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransferOfGradients
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.SpinPot
import Phi44.Proofs.S1314.ColField
import Phi44.Proofs.S1314.TorusExist
import Phi44.Proofs.S1314.TorusLaw
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.correctorRandomField`

The conditional proof `Phi44.Proofs.correctorRandomField_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CorrectorRandomField.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.correctorRandomField : Phi44.CorrectorRandomField.Stmt :=
  Phi44.Proofs.correctorRandomField_of
    Phi44.Proofs.corrector
    Phi44.Proofs.correctorResponseBridge
    Phi44.Proofs.noiseScore
    Phi44.Proofs.hResolventExistsUnique
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.transferOfGradients
    Phi44.Proofs.responseUpToWavelength
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.liftLaw
    Phi44.Proofs.spinsToDomain
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.torusLangevinUniqueLaw
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.spinPotentialRegular
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.chainDomination

end
