module

public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S7.RefPlaneWave

/-!
# `Phi44.Proofs.gaussianReferencePlaneWave`

The conditional proof `Phi44.Proofs.gaussianReferencePlaneWave_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianReference.planeWave.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianReferencePlaneWave : Phi44.GaussianReference.planeWave.Stmt :=
  Phi44.Proofs.gaussianReferencePlaneWave_of
    Phi44.Proofs.torusFourier
    Phi44.Proofs.blockAverageAdjointPlaneWave

end
