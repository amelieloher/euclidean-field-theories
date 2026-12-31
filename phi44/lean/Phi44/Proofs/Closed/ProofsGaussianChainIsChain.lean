module

public import Phi44.Statements.Foundations.S1011.GaussianChain
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Quadratic
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S1011.GChain

/-!
# `Phi44.Proofs.gaussianChainIsChain`

The conditional proof `Phi44.Proofs.gaussianChainIsChain_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GaussianChainIsChain.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gaussianChainIsChain : Phi44.GaussianChainIsChain.Stmt :=
  Phi44.Proofs.gaussianChainIsChain_of
    Phi44.Proofs.referenceMatricesPosDef
    Phi44.Proofs.referenceChain
    Phi44.Proofs.gibbsLawQuadratic

end
