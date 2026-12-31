module

public import SigmaModel.Statements.Step.RawTransport

/-! RawCovariance (L1752, L2097–L2106). The disk output symmetry is an open input. -/

public section

namespace SigmaModel

theorem RawCovariance.proof_of (h : OutputSymmetry.Stmt) : RawCovariance.Stmt :=
  rawCovariance h

end SigmaModel
