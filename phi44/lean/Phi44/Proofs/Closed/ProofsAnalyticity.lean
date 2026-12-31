module

public import Phi44.Statements.S1314.InfVol
import Phi44.Proofs.Closed.ProofsInfiniteVolumePartLimits
import Phi44.Proofs.Closed.ProofsKernelTorus
import Phi44.Proofs.Closed.ProofsKernelTunedLimit
import Phi44.Proofs.Closed.ProofsKernelZ4
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S1314.Analytic
import Phi44.Proofs.S1314.TorusExist

/-!
# `Phi44.Proofs.analyticity`

The conditional proof `Phi44.Proofs.analyticity_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.Analyticity.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.analyticity : Phi44.Analyticity.Stmt :=
  Phi44.Proofs.analyticity_of
    Phi44.Proofs.kernelTorus
    Phi44.Proofs.kernelZ4
    Phi44.Proofs.kernelTunedLimit
    Phi44.Proofs.infiniteVolumePartLimits
    Phi44.Proofs.torusLangevinExists
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedFlowExists

end
