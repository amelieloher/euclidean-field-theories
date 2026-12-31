module

public import SigmaModel.Proofs.Step.ChangeBounds.SharpComponent

/-! # ChangeSiteBounds (L2075–L2080, L2116–L2135)

The site budgets of the kinetic and remaining mask changes combine by the triangle
inequality and additivity of the finite weighted site sum.
-/

public section

namespace SigmaModel

theorem ChangeSiteBounds.proof_of (h : ChangeComponentBounds.Stmt) :
    ChangeSiteBounds.Stmt :=
  changeSiteBounds h

theorem ChangeSiteBounds.proof : ChangeSiteBounds.Stmt :=
  changeSiteBounds ChangeComponentBounds.proof

end SigmaModel
