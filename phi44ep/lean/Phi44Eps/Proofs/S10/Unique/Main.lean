module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Unique.Derivatives
import Phi44Eps.Proofs.S10.Unique.Functional
import Phi44Eps.Proofs.S10.Unique.Shapes

/-!
# Proposition 10.1, Uniqueness

Paper `paper/phi44eps.tex`, `p.fix.unique`, line 3341: the three parts together, from (e.fix.decay) for critical laws and Proposition 10.5.
-/

public section

namespace Phi44Eps.Proofs

/-- **Proposition 10.1, Uniqueness** (line 3341). -/
theorem fixedPointUniqueness_of (h1 : Phi44Eps.CriticalLawDecay.Stmt) (h2 : Phi44Eps.LawComparison.Stmt) : Phi44Eps.FixedPointUniqueness.Stmt :=
  ⟨fixedPointUniquenessFunctional_of h1 h2, fixedPointUniquenessShapes_of h1 h2, fixedPointUniquenessDerivatives_of h1 h2⟩

end Phi44Eps.Proofs
