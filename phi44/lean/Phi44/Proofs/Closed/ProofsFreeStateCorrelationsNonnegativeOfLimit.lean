module

public import Phi44.Statements.Foundations.S1011.FreeState
import Phi44.Proofs.Closed.ProofsGriffithsGinibre
import Phi44.Proofs.S1011.Free

/-!
# `Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit`

The conditional proof `Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt :=
  Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit_of
    Phi44.Proofs.griffithsGinibre

end
