module

public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.S1011.Free
import Phi44.Proofs.S9.DataProb

/-! Nonnegative free-state correlations in the legacy formulation (paper lines 113–115 and 2748). -/

namespace Phi44.Proofs

public theorem freeStateCorrelationsNonnegativeLegacy_of
    (h1 : GibbsMoments.Stmt) (h2 : GriffithsGinibre.Stmt) :
    FreeStateCorrelationsNonnegative.Stmt := by
  intro g hg lam
  have law := freeStateLaw_of h1 h2 dataGibbsIsProbability g hg lam
  exact freeStateCorrelationsNonnegativeOfLimit_of h2 g hg lam (freeState g lam)
    law.1 law.2.2

end Phi44.Proofs
