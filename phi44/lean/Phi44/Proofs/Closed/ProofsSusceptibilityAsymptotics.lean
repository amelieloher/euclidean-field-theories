module

public import Phi44.Statements.P1.SusceptibilityAsymptotics
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFixedLevelFlow
import Phi44.Proofs.Closed.ProofsFlowCoefficients
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateIsTemperedGibbs
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsMovingStop
import Phi44.Proofs.Closed.ProofsOneStep
import Phi44.Proofs.Closed.ProofsSumOfLevelField
import Phi44.Proofs.Closed.ProofsSusceptibilityAntitone
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.Closed.ProofsTwoMassesAtStop
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.P1.Chi

/-!
# `Phi44.Proofs.susceptibilityAsymptotics`

The conditional proof `Phi44.Proofs.susceptibilityAsymptotics_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.SusceptibilityAsymptotics.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.susceptibilityAsymptotics : Phi44.SusceptibilityAsymptotics.Stmt :=
  Phi44.Proofs.susceptibilityAsymptotics_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.tunedTori
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.tunedMass
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.movingStop
    Phi44.Proofs.fixedLevelFlow
    Phi44.Proofs.twoMassesAtStop
    Phi44.Proofs.oneStep
    Phi44.Proofs.flowCoefficients
    Phi44.Proofs.flowExports
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.sumOfLevelField
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.riemannSum
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit
    Phi44.Proofs.freeStateIsTemperedGibbs
    Phi44.Proofs.susceptibilityAntitone

end
