module

public import Phi44.Statements.S8a.Step

/-!
# Assembly of Theorem 8.10

The three parts provide the stiffness, coupling, mass, remainder, and admissibility
conclusions of the one-step theorem (paper lines 2007–2018).
-/

namespace Phi44.Proofs

/-- Assemble the three parts of Theorem 8.10. -/
public theorem oneStep_of (h1 : OneStep.partA.Stmt) (h2 : OneStep.partB.Stmt)
    (h3 : OneStep.partC.Stmt) : OneStep.Stmt :=
  ⟨h1, h2, h3⟩

end Phi44.Proofs
