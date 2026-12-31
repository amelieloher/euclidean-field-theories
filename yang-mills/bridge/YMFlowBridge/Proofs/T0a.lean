import YMFlowBridge.Statements.Group

/-!
# Proof of T0a

`YM.HS.SU.simple` of the helper file `Simple.lean` is the statement for every `n`.
-/

namespace Bridge.T0a

theorem proof : T0a.Stmt := fun n => YM.HS.SU.simple n

end Bridge.T0a
