module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S8a.Symbols

/-!
# `Phi44.Proofs.referenceSymbols`

The conditional proof `Phi44.Proofs.referenceSymbols_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReferenceSymbols.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.referenceSymbols : Phi44.ReferenceSymbols.Stmt :=
  Phi44.Proofs.referenceSymbols_of
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.referenceMatricesPosDef
    Phi44.Proofs.torusFourier
    Phi44.Proofs.riemannSum

end
