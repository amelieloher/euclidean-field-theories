module

public import Phi44.Statements.S1011.BlockCumulant
import Phi44.Proofs.Closed.ProofsConsecutiveCumulants
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsLevelLawChain
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.Closed.ProofsWickMoments
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.Foundations.Fnd.Walk.Green
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S1011.Block

/-!
# `Phi44.Proofs.blockCumulant`

The conditional proof `Phi44.Proofs.blockCumulant_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BlockCumulant.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.blockCumulant : Phi44.BlockCumulant.Stmt :=
  Phi44.Proofs.blockCumulant_of
    Phi44.Proofs.consecutiveCumulants
    Phi44.Proofs.wickMoments
    Phi44.Proofs.levelLawChain
    Phi44.Proofs.infraredBound
    Phi44.Proofs.flowExports
    Phi44.Proofs.tunedTori
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.latticeGreenAsymptotics
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose
    Phi44.Proofs.torusFourier
    Phi44.Proofs.riemannSumOfCellOscillation

end
