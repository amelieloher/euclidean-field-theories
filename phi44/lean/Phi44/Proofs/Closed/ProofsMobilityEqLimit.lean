module

public import Phi44.Statements.P1b.MobilityLimit
import Phi44.Proofs.Closed.ProofsAnalyticity
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalGenerator
import Phi44.Proofs.Closed.ProofsCriticalGradientClosable
import Phi44.Proofs.Closed.ProofsCriticalLangevinExists
import Phi44.Proofs.Closed.ProofsCriticalLangevinStationaryReversible
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsCriticalSlowForm
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsInfiniteVolume
import Phi44.Proofs.Closed.ProofsKernelZ4
import Phi44.Proofs.Closed.ProofsMobility
import Phi44.Proofs.Closed.ProofsSmallMomenta
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.P1.MobLim
import Phi44.Proofs.P1.Noise

/-!
# `Phi44.Proofs.mobilityEqLimit`

The conditional proof `Phi44.Proofs.mobilityEqLimit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.MobilityEqLimit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.mobilityEqLimit : Phi44.MobilityEqLimit.Stmt :=
  Phi44.Proofs.mobilityEqLimit_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.criticalGradientClosable
    Phi44.Proofs.criticalSlowForm
    Phi44.Proofs.criticalGenerator
    Phi44.Proofs.kernelZ4
    Phi44.Proofs.infiniteVolume
    Phi44.Proofs.analyticity
    Phi44.Proofs.smallMomenta
    Phi44.Proofs.mobility
    Phi44.Proofs.criticalLangevinExists
    Phi44.Proofs.latticeNoiseWithInitialField
    Phi44.Proofs.criticalLangevinStationaryReversible

end
