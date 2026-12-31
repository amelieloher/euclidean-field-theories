module

public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc11

public section

namespace YMFlow.M1.F2_3

open MeasureTheory ProbabilityTheory

theorem proof : _root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
    _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
    _root_.YMFlow.Facts.Gauss.RealizeStmt :=
  ⟨Lib.Misc.momentStmt, Lib.Gaussian.ibpStmt, Lib.Misc.modelStmt, Lib.Misc.limitStmt, Lib.Misc.realizeStmt⟩

end YMFlow.M1.F2_3
