module

public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.Closed.ProofsChainConsistency
import Phi44.Proofs.Closed.ProofsFlowDomain
import Phi44.Proofs.Closed.ProofsForwardDomination
import Phi44.Proofs.Closed.ProofsLiftGradient
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S12.Lift

/-!
# `Phi44.Proofs.liftGradientWeak`

The conditional proof `Phi44.Proofs.liftGradientWeak_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.LiftGradient.Weak.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.liftGradientWeak : Phi44.LiftGradient.Weak.Stmt :=
  Phi44.Proofs.liftGradientWeak_of
    Phi44.Proofs.liftGradient
    Phi44.Proofs.liftLaw
    Phi44.Proofs.chainConsistency
    Phi44.Proofs.forwardDomination
    Phi44.Proofs.flowDomain

end
