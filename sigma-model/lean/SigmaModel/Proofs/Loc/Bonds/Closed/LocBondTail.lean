module

public import SigmaModel.Proofs.Loc.Bonds.Closed.LocBondMoment
public import SigmaModel.Proofs.Loc.Bonds.Tail
public import SigmaModel.Proofs.Loc.History.Marginals

/-! `LocBondTail.Stmt`: the inputs of `LocBondTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocBondTail.Stmt` without open inputs. -/
theorem LocBondTail.proof : LocBondTail.Stmt :=
  LocBondTail.proof_of
    SigmaModel.LocBondMoment.proof
    SigmaModel.LocHistoryMarginals.proof

end SigmaModel
