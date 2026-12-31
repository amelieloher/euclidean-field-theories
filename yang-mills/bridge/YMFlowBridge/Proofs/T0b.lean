import YMFlowBridge.Statements.Group

/-!
# Proof of T0b

`YM.HS.SU.slope` of the helper file `Slope.lean` gives `11 (n+2)² / (12 π²)`; the Core's `kappa (n+2)` is the same number, with the cast of `n + 2`.
-/

namespace Bridge.T0b

theorem proof : T0b.Stmt := fun n => by
  rw [YM.HS.SU.slope n, YMFlow.kappa]
  push_cast
  ring

end Bridge.T0b
