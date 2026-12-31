module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsClosedReferenceZ4Limit
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsGaussianReferenceAlias
import Phi44.Proofs.Closed.ProofsGaussianReferenceOnZ4
import Phi44.Proofs.Closed.ProofsReferenceSymbols
import Phi44.Proofs.Closed.ProofsReferenceTotalsOnZ4
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8a.Totals

/-!
# `Phi44.Proofs.referenceTotalsPartRef`

The conditional proof `Phi44.Proofs.referenceTotalsPartRef_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReferenceTotals.partRef.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.referenceTotalsPartRef : Phi44.ReferenceTotals.partRef.Stmt :=
  Phi44.Proofs.referenceTotalsPartRef_of
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.gaussianReferenceAlias
    Phi44.Proofs.referenceSymbols
    Phi44.Proofs.referenceTotalsOnZ4
    Phi44.Proofs.gaussianReferenceOnZ4
    Phi44.Proofs.Closed.referenceZ4Limit
    Phi44.Proofs.referenceMatricesContDiff

end
