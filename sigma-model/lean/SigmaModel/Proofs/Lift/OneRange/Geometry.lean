module

public import SigmaModel.Proofs.Lift.Chords.Weights

/-! Full-block distance bound for LiftOneRange (L4018–L4020). -/

public section

namespace SigmaModel.LiftOneRange

open Tools LiftChordProof

/-- Every site of a block is within one grid side of its centre. -/
theorem block_site_dist_le (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (x y : X.Grp i) :
    (X.per i).dist x y ≤
      X.liftParentDist g i x ((X.per i).blockOf g (X.per (i + 1)) y) + g.side := by
  let T := X.per i
  let U := X.per (i + 1)
  rw [← site_place_dist T, parentDist_eq_place X g i hc]
  refine (placeDist_triangle T (T.sitePlace x)
    (g.blockPlace (U.lift (T.blockOf g U y))) (T.sitePlace y)).trans ?_
  rw [placeDist_symm T (g.blockPlace (U.lift (T.blockOf g U y)))]
  exact add_le_add_right (place_near_parent hg T U hc y) _

end SigmaModel.LiftOneRange
