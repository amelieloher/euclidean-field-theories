module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.Foundations.Fnd.Cumul.Gaussian
import Phi44.Proofs.Foundations.S7.RefZ4.Compose
import Phi44.Proofs.S8a.Wick

/-!
# `Phi44.Proofs.gaussianStepTerms`

The conditional proof `Phi44.Proofs.gaussianStepTerms_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianStepTerms.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianStepTerms : Phi44.GaussianStepTerms.Stmt :=
  Phi44.Proofs.gaussianStepTerms_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceChain
    Phi44.Proofs.referenceChainCompose
    Phi44.Proofs.gibbsLawQuadratic
    Phi44.Proofs.gaussianCumulants
    Phi44.Proofs.jointCumulantMultilinear
    Phi44.Proofs.referenceTotalsPartRef

end
