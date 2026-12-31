module

public import YMFlow.M3.Statements.Common
public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Statements.Frames

/-!
# All statements of milestone M3 (Appendix B, θ = 51/121)

Importing this module loads every statement file of the library together (the files `Joint`, `Slope`, `Frames` and `Common`); Lean rejects a name declared
twice, so its compilation checks that no name occurs twice. There is one node per `Stmt`.
-/
