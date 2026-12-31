module

public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.S1011.Free
import Phi44.Proofs.S9.DataProb

/-! Legacy free-state existence (paper lines 113 and 2739–2748). -/

namespace Phi44.Proofs

/-- The weak convergence and local moment convergence conclusions of the free-state law. -/
public theorem freeStateExistsLegacy_of (h1 : GibbsMoments.Stmt) (h2 : GriffithsGinibre.Stmt) :
    FreeStateExists.Stmt := by
  intro g hg lam
  exact (freeStateLaw_of h1 h2 dataGibbsIsProbability g hg lam).2

end Phi44.Proofs
