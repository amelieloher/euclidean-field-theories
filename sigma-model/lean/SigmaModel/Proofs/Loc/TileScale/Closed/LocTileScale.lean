module

public import SigmaModel.Proofs.Loc.PressureShape.Closed.LocSquareExcess
public import SigmaModel.Proofs.Loc.TileScale.Assembly

/-! `LocTileScale.Stmt`: the inputs of `LocTileScale.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocTileScale.Stmt` without open inputs. -/
theorem LocTileScale.proof : LocTileScale.Stmt :=
  LocTileScale.proof_of
    SigmaModel.LocSquareExcess.proof

end SigmaModel
