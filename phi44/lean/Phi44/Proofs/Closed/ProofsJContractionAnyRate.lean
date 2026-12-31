module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S8a.JContract

/-!
# `Phi44.Proofs.jContractionAnyRate`

The conditional proof `Phi44.Proofs.jContractionAnyRate_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.JContraction.anyRate.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.jContractionAnyRate : Phi44.JContraction.anyRate.Stmt :=
  Phi44.Proofs.jContractionAnyRate_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose
    Phi44.Proofs.gibbsLawQuadratic

end
