module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.Closed.ProofsLawComparison
import Phi44Eps.Proofs.S10.Decay.Main

/-!
# `Phi44Eps.Proofs.criticalLawDecay`

The conditional proof `Phi44Eps.Proofs.criticalLawDecay_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CriticalLawDecay.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.criticalLawDecay : Phi44Eps.CriticalLawDecay.Stmt :=
  Phi44Eps.Proofs.criticalLawDecay_of
    Phi44Eps.Proofs.lawComparison

end
