module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.Closed.ProofsOneFormIdentity
import Phi44.Proofs.Closed.ProofsResponseFamilyExistsUnique
import Phi44.Proofs.P1.Walk
import Phi44.Proofs.S1314.KTorus
import Phi44.Proofs.S1314.TorusLaw
import Phi44.Proofs.S1314.TorusRevClosed

/-!
# `Phi44.Proofs.kernelTorus`

The conditional proof `Phi44.Proofs.kernelTorus_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.KernelTorus.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.kernelTorus : Phi44.KernelTorus.Stmt :=
  Phi44.Proofs.kernelTorus_of
    Phi44.Proofs.walkBounds
    Phi44.Proofs.torusLangevinStationaryReversible
    Phi44.Proofs.torusLangevinUniqueLaw
    Phi44.Proofs.oneFormIdentity
    Phi44.Proofs.responseFamilyExistsUnique

end
