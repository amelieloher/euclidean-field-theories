module

public import SigmaModel.Proofs.Loc.PressureShape.Closed.LocSquareExcess
public import SigmaModel.Proofs.Loc.TileScale.Assembly
public import SigmaModel.Proofs.Loc.Tiles.TileMoment

/-! `LocTiles.Stmt`: the inputs of `LocTiles.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocTiles.Stmt` without open inputs. -/
theorem LocTiles.proof : LocTiles.Stmt :=
  LocTiles.proof_of
    SigmaModel.LocTileMoment.proof
    SigmaModel.LocSquareExcess.proof

end SigmaModel
