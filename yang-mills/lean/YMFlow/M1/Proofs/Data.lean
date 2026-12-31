module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.Data.PartA
public import YMFlow.M1.Proofs.Data.PartB
public import YMFlow.M1.Proofs.Data.PartC
public import YMFlow.M1.Proofs.Data.PartD
public import YMFlow.M1.Proofs.Data.PartDW
public import YMFlow.M1.Proofs.Data.PartE

public section

noncomputable section

namespace YMFlow.M1.Data

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Calc.DiagStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧
      _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧ _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Weak.Stmt N ε K) →
    (_root_.YMFlow.Side.Stmt N ε K) → (_root_.YMFlow.Normal.Stmt N ε K) →
    (_root_.YMFlow.Sbar.Stmt N ε K) → _root_.YMFlow.Data.Stmt N ε K := by
  intro N ε K hCalc hSU hW hSd hN hSb
  have hE := hCalc.2.2.1
  have hA : _root_.YMFlow.Data.PartA N ε K := partA hW hSd
  exact ⟨hA, partB hSU hE K hA hSb, partC hSU hE K hN, partD hSU hE, partDW hSU hE K hN,
    partE hE hSU⟩

end YMFlow.M1.Data
