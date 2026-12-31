module

public import SigmaModel.Proofs.Loc.TileScale.DyadicGeometry
public import SigmaModel.Statements.Loc.Assembly

/-!
# Tile scale and tile estimates

`LocTileScale.Stmt` combines the dyadic choice with the square excess estimate
at L3225 and L3240. `LocTiles.Stmt` assembles both conclusions of L3220–L3226.
-/

public section

namespace SigmaModel

theorem LocTileScale.proof_of (pressure : LocSquareExcess.Stmt) : LocTileScale.Stmt :=
  locTileScaleAssembly LocDyadicTileGeometry.proof pressure

theorem LocTiles.proof_of (tiles : LocTileMoment.Stmt) (pressure : LocSquareExcess.Stmt) :
    LocTiles.Stmt :=
  locTilesAssembly tiles LocDyadicTileGeometry.proof pressure

end SigmaModel
