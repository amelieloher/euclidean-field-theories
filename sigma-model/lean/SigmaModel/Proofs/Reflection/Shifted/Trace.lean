module

public import SigmaModel.Proofs.Bg.Oper.Powers.KernelTraces
public import SigmaModel.Proofs.Reflection.Shifted.Cycle
public import SigmaModel.Statements.Reflection.Assembly

/-!
# RowShiftedTrace

At positive integer time `t ≥ 2`, the trace with the row translation
is the partition function of the inclined torus (L7163–L7191).
-/

public section

namespace SigmaModel

theorem RowShiftedTrace.proof : RowShiftedTrace.Stmt :=
  rowShiftedTrace_assembly Bg.TraceTwistedPowers.proof RowShiftedCycle.proof

end SigmaModel
