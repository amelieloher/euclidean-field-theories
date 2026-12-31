module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.Griffiths

/-!
# `Phi44.Proofs.griffithsGinibre`

The conditional proof `Phi44.Proofs.griffithsGinibre_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GriffithsGinibre.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.griffithsGinibre : Phi44.GriffithsGinibre.Stmt :=
  Phi44.Proofs.griffithsGinibre_of
    Phi44.Proofs.dataGibbsIsProbability

end
