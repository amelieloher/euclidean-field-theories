module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Volume
public import YMFlow.M1.Statements.Main

/-!
# All statements of the proof of Theorem M1 (the working note for M1)

Importing this module loads every statement file of the library together; Lean rejects a name declared
twice, so its compilation checks that no name occurs twice. The list of the statements with their
numbers is given by the `Stmt` declarations of these files.
-/
