module

public import Phi44.Statements.S7.ConsecutiveLevels
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.Foundations.Fnd.Walk.Green
import Phi44.Proofs.S7.Levels

/-!
# `Phi44.Proofs.consecutiveLevels`

The conditional proof `Phi44.Proofs.consecutiveLevels_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ConsecutiveLevels.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.consecutiveLevels : Phi44.ConsecutiveLevels.Stmt :=
  Phi44.Proofs.consecutiveLevels_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.torusFourier
    Phi44.Proofs.torusPoissonSummation
    Phi44.Proofs.contourShiftPeriodic
    Phi44.Proofs.contourShiftEuclidean
    Phi44.Proofs.riemannSum
    Phi44.Proofs.latticeGreenAsymptotics

end
