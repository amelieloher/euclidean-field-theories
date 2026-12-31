module

public import Phi44.Statements.S9.TunedTori
import Phi44.Proofs.Closed.ProofsBelowTunedMass
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsExtremalMeasures
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.Closed.ProofsMovingStop
import Phi44.Proofs.Closed.ProofsPressureLimit
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTwoMassesAtStop
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.Tori

/-!
# `Phi44.Proofs.tunedTori`

The conditional proof `Phi44.Proofs.tunedTori_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TunedTori.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.tunedTori : Phi44.TunedTori.Stmt :=
  Phi44.Proofs.tunedTori_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.twoMassesAtStop
    Phi44.Proofs.movingStop
    Phi44.Proofs.belowTunedMass
    Phi44.Proofs.tunedMass
    Phi44.Proofs.extremalMeasures
    Phi44.Proofs.pressureLimit
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.griffithsGinibre
    Phi44.Proofs.dataGibbsIsProbability

end
