module

public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Proofs.PolyBridge.Ins
public import YMFlow.M2.Proofs.PolyBridge.FeLoc
import YMFlow.Lib.Poly.Poly04

/-!
# x.polybridge: polynomial interpolation, the covariance formula, the recursion, the bridge, locality

The nine clauses are proved in the helper files: `Interp` (`Interp.lean`), `CovFormula`
(`Cov.lean`), `Rec`, `Bridge`, `Integ` (`Bridge.lean`), `Ins` (`Ins.lean`), `LocMG`, `Loc` (`Loc.lean`) and `FeLoc`
(`FeLoc.lean`). The hypothesis (x.heatgauss) is not used.
-/

public section

namespace YMFlow.M2.Proofs.PolyBridge

theorem proof : ∀ (N : ℕ), (∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.M2.HeatGauss.Stmt N ε K) → _root_.YMFlow.M2.PolyBridge.Stmt N :=
  fun N _ => ⟨Lib.Poly.interp N, Lib.Poly.covFormula N, Lib.Poly.rec N, Lib.Poly.bridge N, loc N, ins N, locMG N, Lib.Poly.integ N, feLoc N⟩

end YMFlow.M2.Proofs.PolyBridge
