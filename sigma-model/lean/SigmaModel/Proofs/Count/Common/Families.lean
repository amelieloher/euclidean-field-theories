module

public import SigmaModel.Statements.Count.Families

/-! # CountCommonFamilies (L6823–L6857)
The common family bounds follow by the invariant box and triangular decay assembly.
-/

public section

namespace SigmaModel

theorem CountCommonFamilies.proof_of (hBox : FormalBox.Stmt) (hSym : FormalSymmetry.Stmt)
    (hDecay : DriftTriangularDecay.Stmt) : CountCommonFamilies.Stmt :=
  countCommonFamilies hBox hSym hDecay

end SigmaModel
