module

public import Phi44.Statements.S9.CriticalPoint
import Phi44.Proofs.Closed.ProofsBelowTunedMass
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.Closed.ProofsFlowExports
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGppsCriterion
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.Closed.ProofsInfraredBound
import Phi44.Proofs.Closed.ProofsMovingStop
import Phi44.Proofs.Closed.ProofsPressureLimit
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTwoMassesAtStop
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.P1.Green
import Phi44.Proofs.S9.Crit
import Phi44.Proofs.S9.DataProb

/-!
# `Phi44.Proofs.criticalPoint`

The conditional proof `Phi44.Proofs.criticalPoint_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.CriticalPoint.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.criticalPoint : Phi44.CriticalPoint.Stmt :=
  Phi44.Proofs.criticalPoint_of
    Phi44.Proofs.twoMassesAtStop
    Phi44.Proofs.movingStop
    Phi44.Proofs.belowTunedMass
    Phi44.Proofs.tunedMass
    Phi44.Proofs.flowExports
    Phi44.Proofs.extremalMeasures
    Phi44.Proofs.pressureLimit
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.griffithsGinibre
    Phi44.Proofs.infraredBound
    Phi44.Proofs.gppsCriterion
    Phi44.Proofs.dataGibbsIsProbability
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit
    Phi44.Proofs.latticeGreenFunction
    Phi44.Proofs.torusFourier
    Phi44.Proofs.riemannSumOfCellOscillation

end
