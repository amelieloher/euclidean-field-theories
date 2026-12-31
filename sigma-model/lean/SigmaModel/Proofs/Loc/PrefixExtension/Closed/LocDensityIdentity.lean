module

public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Loc.PrefixExtension.DensityIdentity

/-! `LocDensityIdentity.Stmt`: the inputs of `LocDensityIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocDensityIdentity.Stmt` without open inputs. -/
theorem LocDensityIdentity.proof : LocDensityIdentity.Stmt :=
  LocDensityIdentity.proof_of
    SigmaModel.LocHistoryMarginals.proof

end SigmaModel
