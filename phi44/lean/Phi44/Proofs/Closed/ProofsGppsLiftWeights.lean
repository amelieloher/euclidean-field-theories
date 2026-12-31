module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Phi44.Proofs.Foundations.GPPS.Block
import Phi44.Proofs.Foundations.GPPS.Lifts

/-!
# `Phi44.Proofs.gppsLiftWeights`

The conditional proof `Phi44.Proofs.gppsLiftWeights_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.GPPSLiftWeights.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.gppsLiftWeights : Phi44.GPPSLiftWeights.Stmt :=
  Phi44.Proofs.gppsLiftWeights_of
    Phi44.Proofs.gppsBlockMoments_of

end
