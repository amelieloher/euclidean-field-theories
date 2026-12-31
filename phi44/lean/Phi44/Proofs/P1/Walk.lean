module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.P1.Walk.Compare
import Phi44.Proofs.P1.Walk.Iterate
import Phi44.Proofs.P1.Walk.WalkBound

/-! The random-walk bounds of Section 13.1, paper lines 4452–4483. -/

namespace Phi44.Proofs

public theorem walkBounds : Phi44.WalkBounds.Stmt :=
  ⟨Walk.iterate, Walk.torus_walkbound, Walk.box_walkbound, Walk.compare⟩

end Phi44.Proofs
