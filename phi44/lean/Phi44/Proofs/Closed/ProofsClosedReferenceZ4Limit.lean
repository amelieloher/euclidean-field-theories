module

public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Poisson
import Phi44.Proofs.Foundations.S7.RefZ4
import Phi44.Proofs.S7.RefZ4Kernels

/-!
# `Phi44.Proofs.Closed.referenceZ4Limit`

The conditional proof `Phi44.Proofs.referenceZ4Limit` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReferenceZ4.limit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.Closed.referenceZ4Limit : Phi44.ReferenceZ4.limit.Stmt :=
  Phi44.Proofs.referenceZ4Limit
    Phi44.Proofs.torusPoissonSummation
    Phi44.Proofs.gaussianReferencePlaneWave
    Phi44.Proofs.referenceChainOnZ4

end
