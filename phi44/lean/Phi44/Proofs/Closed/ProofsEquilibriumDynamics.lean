module

public import Phi44.Statements.P1b.EquilibriumDynamics
import Phi44.Proofs.Closed.ProofsCorrectorLocalApproximation
import Phi44.Proofs.Closed.ProofsCriticalCovariance
import Phi44.Proofs.Closed.ProofsCriticalDynamicsSupBound
import Phi44.Proofs.Closed.ProofsCriticalDynamicsTorusLimit
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalLangevinExists
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Phi44.Proofs.Closed.ProofsCriticalLangevinUnique
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsHResolventExistsUnique
import Phi44.Proofs.Closed.ProofsInfiniteVolume
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsLinearDynamicsExists
import Phi44.Proofs.Closed.ProofsLinearDynamicsUniqueLaw
import Phi44.Proofs.Closed.ProofsMobility
import Phi44.Proofs.Closed.ProofsMobilityEqLimit
import Phi44.Proofs.Closed.ProofsResponseAllMomenta
import Phi44.Proofs.Closed.ProofsResponseComparison
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.Closed.ProofsResponseIdentities
import Phi44.Proofs.Closed.ProofsTorusSectorResponseBridge
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.P1.Kernel4
import Phi44.Proofs.P1.Noise
import Phi44.Proofs.P1.OU
import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S1314.Noise
import Phi44.Proofs.S1314.TorusExist
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.equilibriumDynamics`

The conditional proof `Phi44.Proofs.equilibriumDynamics_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.EquilibriumDynamics.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.equilibriumDynamics : Phi44.EquilibriumDynamics.Stmt :=
  Phi44.Proofs.equilibriumDynamics_of
    Phi44.Proofs.mobilityEqLimit
    Phi44.Proofs.mobility
    Phi44.Proofs.infiniteVolume
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.tunedTori
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.criticalCovariance
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit
    Phi44.Proofs.criticalLangevinExists
    Phi44.Proofs.criticalLangevinUnique
    Phi44.Proofs.criticalLangevinStationaryReversible
    Phi44.Proofs.criticalDynamicsSupBound
    Phi44.Proofs.criticalDynamicsTorusLimit
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.restrictNoiseIsWhite
    Phi44.Proofs.latticeNoiseWithInitialField
    Phi44.Proofs.linearDynamicsExists
    Phi44.Proofs.linearDynamicsUniqueLaw
    Phi44.Proofs.freeFieldCovarianceIntegrable
    Phi44.Proofs.flowExports
    Phi44.Proofs.infraredBound
    Phi44.Proofs.responseIdentities
    Phi44.Proofs.responseAllMomenta
    Phi44.Proofs.responseComparison
    Phi44.Proofs.torusSectorResponseBridge
    Phi44.Proofs.correctorLocalApproximation
    Phi44.Proofs.torusPoissonSummation
    Phi44.Proofs.responseFamilyExistsUnique
    Phi44.Proofs.formResolventExistsUnique
    Phi44.Proofs.hResolventExistsUnique

end
