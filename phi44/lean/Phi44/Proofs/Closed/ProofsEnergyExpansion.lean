module

public import Phi44.Statements.S8a.Coordinates
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.S8a.Expand

/-!
# `Phi44.Proofs.energyExpansion`

The conditional proof `Phi44.Proofs.energyExpansion_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.EnergyExpansion.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.energyExpansion : Phi44.EnergyExpansion.Stmt :=
  Phi44.Proofs.energyExpansion_of
    Phi44.Proofs.gaussianReference

end
