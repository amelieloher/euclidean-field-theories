module

public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Foundations.Fnd.Contour
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.Foundations.Fnd.Walk.Gaussian
import Phi44.Proofs.Foundations.Fnd.Walk.Torus
import Phi44.Proofs.S7.Ref

/-!
# `Phi44.Proofs.gaussianReference`

The conditional proof `Phi44.Proofs.gaussianReference_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianReference.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianReference : Phi44.GaussianReference.Stmt :=
  Phi44.Proofs.gaussianReference_of
    Phi44.Proofs.gaussianReferencePlaneWave
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.gaussianReferenceInequalities
    Phi44.Proofs.torusFourier
    Phi44.Proofs.torusPoissonSummation
    Phi44.Proofs.contourShiftPeriodic
    Phi44.Proofs.randomWalkKernelGaussianBound
    Phi44.Proofs.randomWalkKernelTorus

end
