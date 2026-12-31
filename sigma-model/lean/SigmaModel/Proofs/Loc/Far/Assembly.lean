module

public import SigmaModel.Statements.Loc.DerivativeAssembly
public import SigmaModel.Proofs.Loc.Far.Closed

/-! Assembly of p.loc.derivatives (L2858–L2870, L3021) with a common exponent. -/

public section

namespace SigmaModel

theorem LocDerivatives.proof_of (near : LocDerivativeNear.Stmt) : LocDerivatives.Stmt :=
  locDerivativesAssembly near LocDerivativeFar.proof

end SigmaModel
