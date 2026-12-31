module

public import Phi44.Statements.S8b.MovingStop
import Phi44.Proofs.Closed.ProofsShooting
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.S8b.Below

/-!
# `Phi44.Proofs.belowTunedMass`

The conditional proof `Phi44.Proofs.belowTunedMass_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.BelowTunedMass.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.belowTunedMass : Phi44.BelowTunedMass.Stmt :=
  Phi44.Proofs.belowTunedMass_of
    Phi44.Proofs.shooting
    Phi44.Proofs.tunedMass

end
