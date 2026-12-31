module

public import Phi44.Statements.S8a.Coordinates
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartEnergy
import Phi44.Proofs.Closed.ProofsReferenceTotalsPartRef
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8a.Fit

/-!
# `Phi44.Proofs.fittedEquation`

The conditional proof `Phi44.Proofs.fittedEquation_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FittedEquation.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.fittedEquation : Phi44.FittedEquation.Stmt :=
  Phi44.Proofs.fittedEquation_of
    Phi44.Proofs.referenceTotalsPartRef
    Phi44.Proofs.referenceTotalsPartEnergy
    Phi44.Proofs.referenceMatricesContDiff

end
