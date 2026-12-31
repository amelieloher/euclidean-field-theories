module

public import Phi44.Statements.S1011.TunedEnergies
import Phi44.Proofs.Closed.ProofsGaussianReference
import Phi44.Proofs.S1011.Energy.Profile

/-!
# `Phi44.Proofs.tunedEnergiesPartProfile`

The conditional proof `Phi44.Proofs.tunedEnergiesPartProfile_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TunedEnergies.partProfile.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.tunedEnergiesPartProfile : Phi44.TunedEnergies.partProfile.Stmt :=
  Phi44.Proofs.tunedEnergiesPartProfile_of
    Phi44.Proofs.gaussianReference

end
