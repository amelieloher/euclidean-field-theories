module

public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.Lift.Classical

/-!
# `Phi44.Proofs.liftGradient`

The conditional proof `Phi44.Proofs.liftGradient_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.LiftGradient.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.liftGradient : Phi44.LiftGradient.Stmt :=
  Phi44.Proofs.liftGradient_of
    Phi44.Proofs.liftLaw

end
