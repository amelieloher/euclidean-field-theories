module

public import Phi44.Statements.S1011.Covariance
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsPoissonSlices
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.S1011.Cov

/-!
# `Phi44.Proofs.criticalCovariance`

The conditional proof `Phi44.Proofs.criticalCovariance_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalCovariance.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalCovariance : Phi44.CriticalCovariance.Stmt :=
  Phi44.Proofs.criticalCovariance_of
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.flowExports
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.gaussianReferencePlaneWave
    Phi44.Proofs.torusFourier
    Phi44.Proofs.riemannSumOfCellOscillation
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedTori
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.poissonSlices
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit

end
