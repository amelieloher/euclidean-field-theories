module

public import Phi44.Statements.P1b.GaussianIBP
import Phi44.Proofs.Closed.ProofsAnalyticity
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalGenerator
import Phi44.Proofs.Closed.ProofsCriticalGradientClosable
import Phi44.Proofs.Closed.ProofsCriticalLangevinExists
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsCriticalSlowForm
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsInfiniteVolume
import Phi44.Proofs.Closed.ProofsKernelZ4
import Phi44.Proofs.Closed.ProofsMobility
import Phi44.Proofs.Closed.ProofsMobilityEqLimit
import Phi44.Proofs.Closed.ProofsSmallMomenta
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.P1.BL
import Phi44.Proofs.P1.Noise

/-!
# `Phi44.Proofs.approxGaussianIBP`

The conditional proof `Phi44.Proofs.approxGaussianIBP_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ApproxGaussianIBP.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.approxGaussianIBP : Phi44.ApproxGaussianIBP.Stmt :=
  Phi44.Proofs.approxGaussianIBP_of
    Phi44.Proofs.mobilityEqLimit
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit
    Phi44.Proofs.criticalPoint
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

end
