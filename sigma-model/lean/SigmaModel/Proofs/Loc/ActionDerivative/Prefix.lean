module

public import SigmaModel.Statements.Loc.Prefix
import SigmaModel.Proofs.Loc.PrefixExtension.Margin
import SigmaModel.Proofs.Loc.ActionDerivative.Action
import SigmaModel.Proofs.Loc.ActionDerivative.Block

/-! `LocPrefix` combines the geometric extension and the two bounds on
ordered derivatives (L2734–L2745). -/

public section

namespace SigmaModel

theorem LocPrefix.proof : LocPrefix.Stmt :=
  ⟨LocPrefixExtension.proof, LocActionDerivative.proof, LocBlockDerivative.proof⟩

end SigmaModel
