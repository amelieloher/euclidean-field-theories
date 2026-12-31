module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S8a.JContract

/-!
# `Phi44.Proofs.jContractionPartI`

The conditional proof `Phi44.Proofs.jContractionPartI_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.JContraction.partI.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.jContractionPartI : Phi44.JContraction.partI.Stmt :=
  Phi44.Proofs.jContractionPartI_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose
    Phi44.Proofs.gibbsLawQuadratic

end
