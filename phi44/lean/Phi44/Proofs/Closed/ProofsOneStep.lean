module

public import Phi44.Statements.S8a.Step
import Phi44.Proofs.Closed.ProofsOneStepPartA
import Phi44.Proofs.Closed.ProofsOneStepPartB
import Phi44.Proofs.Closed.ProofsOneStepPartC
import Phi44.Proofs.S8a.StepC

/-!
# `Phi44.Proofs.oneStep`

The conditional proof `Phi44.Proofs.oneStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.OneStep.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.oneStep : Phi44.OneStep.Stmt :=
  Phi44.Proofs.oneStep_of
    Phi44.Proofs.oneStepPartA
    Phi44.Proofs.oneStepPartB
    Phi44.Proofs.oneStepPartC

end
