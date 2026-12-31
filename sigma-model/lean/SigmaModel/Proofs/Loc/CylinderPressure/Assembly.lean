module

public import SigmaModel.Statements.Loc.Assembly
public import SigmaModel.Statements.Loc.Prefix

/-! `LocRectanglePrefix` specializes the prefix at L2781–L2783.
`LocRectangle` assembles the pressure comparison, prefix, and bond moments at L2770–L2776. -/

public section

namespace SigmaModel

theorem LocRectanglePrefix.proof : LocRectanglePrefix.Stmt :=
  locRectanglePrefix

theorem LocRectangle.proof_of (hExists : LocPressureExists.Stmt)
    (hPressure : LocRectanglePressure.Stmt) (hBonds : LocBondMoment.Stmt) :
    LocRectangle.Stmt :=
  ⟨hExists, hPressure, LocRectanglePrefix.proof, hBonds⟩

end SigmaModel
