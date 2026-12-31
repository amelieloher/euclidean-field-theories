module

public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceInequalities
import Phi44.Proofs.Foundations.S7.RefZ4
import Phi44.Proofs.S7.RefZ4Kernels.Gaussian

/-!
# `Phi44.Proofs.gaussianReferenceOnZ4`

The conditional proof `Phi44.Proofs.gaussianReferenceOnZ4_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianReference.onZ4.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianReferenceOnZ4 : Phi44.GaussianReference.onZ4.Stmt :=
  Phi44.Proofs.gaussianReferenceOnZ4_of
    Phi44.Proofs.Closed.referenceZ4Limit
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceInequalities
    Phi44.Proofs.referenceChainOnZ4

end
