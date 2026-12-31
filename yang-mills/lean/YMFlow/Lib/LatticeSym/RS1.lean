module

public import YMFlow.M3.Statements.Common

/-!
# YMFlow.Lib.LatticeSym.RS1

Library subject `LatticeSym`: a declaration used by other proofs,
copied here unchanged except for its namespace. Source:

- `YMFlow.M3.Proofs.TwoVertices.Sites` (`cfgDist_ge`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem cfgDist_ge {k : ℕ} (c : Fin (k + 1) → JSlot N) (r : Fin (k + 1)) :
    enorm4 ((jointSiteSites b).pos (c r).1 - ptR (sCellPt b (c 0).1)) ≤ cfgDist b c := by
  unfold cfgDist
  exact le_ciSup (f := fun r : Fin (k + 1) => enorm4 ((jointSiteSites b).pos (c r).1 - ptR (sCellPt b (c 0).1)))
    (Set.finite_range _).bddAbove r

end YMFlow.Lib.LatticeSym
