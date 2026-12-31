module

public import Phi44.Statements.P1.GaussianCouplingBound
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.Closed.ProofsCriticalCovariance
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.P1.Couple
import Phi44.Proofs.S1011.Link

/-!
# `Phi44.Proofs.gaussianCouplingBound`

The conditional proof `Phi44.Proofs.gaussianCouplingBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianCouplingBound.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianCouplingBound : Phi44.GaussianCouplingBound.Stmt :=
  Phi44.Proofs.gaussianCouplingBound_of
    Phi44.Proofs.oneLink
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedMass
    Phi44.Proofs.boundsAtEveryField
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.infraredBound
    Phi44.Proofs.blockAverageAdjointPlaneWave
    Phi44.Proofs.riemannSum
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.tunedTori
    Phi44.Proofs.criticalCovariance
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.tunedFlowExists

end
