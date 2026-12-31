module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.Closed.ProofsCriticalDynamicsSupBound
import Phi44.Proofs.Closed.ProofsCriticalDynamicsTorusLimit
import Phi44.Proofs.Closed.ProofsCriticalLangevinUnique
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsKernelTorus
import Phi44.Proofs.Closed.ProofsTorusLatticeWalkComparison
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.S1314.KLimit
import Phi44.Proofs.S1314.Noise
import Phi44.Proofs.S1314.Series
import Phi44.Proofs.S1314.TorusExist
import Phi44.Proofs.S1314.TorusLaw
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.kernelTunedLimit`

The conditional proof `Phi44.Proofs.kernelTunedLimit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.KernelTunedLimit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.kernelTunedLimit : Phi44.KernelTunedLimit.Stmt :=
  Phi44.Proofs.kernelTunedLimit_of
    Phi44.Proofs.kernelTorus
    Phi44.Proofs.criticalDynamicsTorusLimit
    Phi44.Proofs.criticalDynamicsSupBound
    Phi44.Proofs.criticalLangevinUnique
    Phi44.Proofs.torusLatticeWalkComparison
    Phi44.Proofs.latticeWalkSeriesDomain
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.torusLangevinUniqueLaw
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.restrictNoiseIsWhite
    Phi44.Proofs.tunedTori
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowExports

end
