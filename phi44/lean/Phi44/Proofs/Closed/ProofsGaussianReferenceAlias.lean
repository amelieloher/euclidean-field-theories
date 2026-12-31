module

public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.S7.RefAlias

/-!
# `Phi44.Proofs.gaussianReferenceAlias`

The conditional proof `Phi44.Proofs.gaussianReferenceAlias_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianReference.alias.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianReferenceAlias : Phi44.GaussianReference.alias.Stmt :=
  Phi44.Proofs.gaussianReferenceAlias_of
    Phi44.Proofs.torusFourier
    Phi44.Proofs.torusPoissonSummation
    Phi44.Proofs.contourShiftPeriodic
    Phi44.Proofs.gaussianReferencePlaneWave

end
