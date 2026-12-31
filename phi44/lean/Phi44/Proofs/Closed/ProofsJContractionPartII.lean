module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S8a.JContract2

/-!
# `Phi44.Proofs.jContractionPartII`

The conditional proof `Phi44.Proofs.jContractionPartII_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.JContraction.partII.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.jContractionPartII : Phi44.JContraction.partII.Stmt :=
  Phi44.Proofs.jContractionPartII_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose
    Phi44.Proofs.torusFourier
    Phi44.Proofs.blockAverageAdjointPlaneWave
    Phi44.Proofs.torusPoissonSummation

end
