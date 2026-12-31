module

public import YMFlow.M1.Statements.Facts
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Defs.Group
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import YMFlow.M1.Defs.Joint
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart09

public section

namespace YMFlow.M1.F2_5

theorem proof : ∀ (N : ℕ), _root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N :=
  fun N => ⟨Lib.Haar.invStmt N, Lib.Haar.posStmt N, Lib.SUChart.finrank_lie, Lib.SUChart.haarChart_nonempty N⟩

end YMFlow.M1.F2_5
