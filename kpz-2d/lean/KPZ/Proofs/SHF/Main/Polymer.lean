module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.SHF.PolymerExists
import KPZ.Proofs.SHF.Polymer.Approx.Dilate

/-!
# The polymer of a limit point of the SHF paper

Source: `paper-shf/sections/01-introduction.tex:277-280` ((e.polymer)) and Theorem E(a)
(`paper-shf/sections/01-introduction.tex:282-289`, proof `paper-shf/sections/07-polymer.tex:47-65`).

Every θ-limit point has, for every `b > 0` and `T > 2b`, an almost surely unique polymer: the
reduction `KPZ.SHF.polymerExists_of_ref` to reference limit points, and the polymer of a reference
limit point at every `b > 0` (`KPZ.SHF.PolymerApprox.exists_isPolymerOf_ref`).
-/

namespace KPZ.SHF

/-- **The polymer of a limit point exists and is unique** (`PolymerExists.Stmt`). -/
public theorem polymerExists : PolymerExists.Stmt :=
  polymerExists_of_ref fun _ _ _ _ _ _ hZ₀ b T h hb hbT =>
    PolymerApprox.exists_isPolymerOf_ref hZ₀ b T h hb hbT

end KPZ.SHF
