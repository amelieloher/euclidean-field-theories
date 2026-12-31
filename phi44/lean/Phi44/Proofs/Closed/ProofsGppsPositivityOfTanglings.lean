module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Block
import Phi44.Proofs.Foundations.GPPS.Ising
import Phi44.Proofs.Foundations.GPPS.Support

/-!
# `Phi44.Proofs.gppsPositivityOfTanglings`

The conditional proof `Phi44.Proofs.gppsPositivityOfTanglings_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSPositivityOfTanglings.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsPositivityOfTanglings : Phi44.GPPSPositivityOfTanglings.Stmt :=
  Phi44.Proofs.gppsPositivityOfTanglings_of
    Phi44.Proofs.gppsIsingSwitching_of
    Phi44.Proofs.gppsBlockMoments_of

end
