module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8a.Fit

/-!
# `Phi44.Proofs.referenceTotalsPartEnergy`

The conditional proof `Phi44.Proofs.referenceTotalsPartEnergy_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.ReferenceTotals.partEnergy.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.referenceTotalsPartEnergy : Phi44.ReferenceTotals.partEnergy.Stmt :=
  Phi44.Proofs.referenceTotalsPartEnergy_of
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.gaussianReference
    Phi44.Proofs.referenceMatricesContDiff

end
