module

public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import YMFlow.Lib.Misc.Misc02
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import YMFlow.M1.Defs.Gauge
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.SUChart.SUChart01

/-!
# Fact 2.6 (matrices and calculus): the proved parts (a) and (d)

(a) Unitary matrices are diagonalised by a unitary matrix (`Diag`); (d) the formulas for the
derivatives of `exp` through the Dyson series (`Dyson`, `DysonSeries`, `Simplex`, `ExpMat`), the bounds
for skew-Hermitian arguments (`Frob`, `Bounds`, `LieExp`) and the derivatives of the logarithm
(`LogAnalytic`, `LogBound`, `LogBound2`).
-/

public section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.F2_6

open YMFlow Facts

theorem proof : ∀ (N : ℕ), _root_.YMFlow.Facts.Calc.DiagStmt N ∧
    _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧ _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧
    _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N :=
  fun N => ⟨fun _ hV => Lib.SUChart.diag_unitary hV, Lib.Misc.expDeriv N, Lib.Misc.expBounds N, Lib.Misc.expDerivAll N⟩

end YMFlow.M1.F2_6
