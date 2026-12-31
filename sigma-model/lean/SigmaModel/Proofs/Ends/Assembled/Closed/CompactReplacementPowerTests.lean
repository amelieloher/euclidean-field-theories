module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Ends.Assembled.CompactReplacementPowerTests

/-! `CompactReplacementPowerTests.Stmt`: the inputs of `CompactReplacementPowerTests.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacementPowerTests.Stmt` without open inputs. -/
theorem CompactReplacementPowerTests.proof : CompactReplacementPowerTests.Stmt :=
  CompactReplacementPowerTests.proof_of
    SigmaModel.Bg.TorusPaths.proof

end SigmaModel
