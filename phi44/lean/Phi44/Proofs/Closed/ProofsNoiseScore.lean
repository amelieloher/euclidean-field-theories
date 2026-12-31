module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.Closed.ProofsForwardDomination
import Phi44.Proofs.S12.Chain
import Phi44.Proofs.S1314.NoiseScore

/-!
# `Phi44.Proofs.noiseScore`

The conditional proof `Phi44.Proofs.noiseScore_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.NoiseScore.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.noiseScore : Phi44.NoiseScore.Stmt :=
  Phi44.Proofs.noiseScore_of
    Phi44.Proofs.liftLaw
    Phi44.Proofs.forwardDomination

end
