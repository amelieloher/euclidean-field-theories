module

public import YMFlow.M2.Statements.Common
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.Main

/-!
# All statements of M2 (docs/M2)

Importing this module loads every statement file of the library together (the files `Linear`, `Heat`, `Flow`, `OneStep`, `Contraction`, `OneLoop`, `Main`, their part
`OneLoop/Dom`, and `Common`); Lean rejects a name declared twice, so its compilation checks that no name occurs twice. The list of the statements with their numbers is
given by the `Stmt` declarations of these files.
-/
