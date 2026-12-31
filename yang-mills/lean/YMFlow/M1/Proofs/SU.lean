module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.SU.Haar
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.Chebyshev
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.SUChart.SUChart08

public section

namespace YMFlow.M1.SU

/-- Statement 2.8 (note:294-302): the facts about `SU(N)`. Only `Facts.Calc.DiagStmt` (the
diagonalisation of unitary matrices) and `Facts.Haar.ChartStmt` (the exponential chart of the Haar
measure) are used. -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.Facts.Calc.DiagStmt N ∧
    _root_.YMFlow.Facts.Calc.ExpDerivStmt N ∧ _root_.YMFlow.Facts.Calc.ExpBoundsStmt N ∧
    _root_.YMFlow.Facts.Calc.ExpDerivAllStmt N) → _root_.YMFlow.Facts.SU.Stmt N := by
  intro N ⟨_, _, hChart⟩ ⟨hDiag, _, _, _⟩ hN2
  have hN : 0 < N := by omega
  obtain ⟨hdim, ⟨H⟩⟩ := hChart
  refine ⟨Lib.Resolvent.absSU_mul hN, fun V g => Lib.Resolvent.absSU_conj V g, Lib.Resolvent.absSU_inv, Lib.SUChart.absSU_expSU_le hN,
    ⟨(N : ℝ) ^ 3 * Real.pi, by positivity, fun V => Lib.SUChart.exists_log hN hDiag V⟩,
    Lib.SUChart.logRadius_exists hN hDiag, haar_small hN H hdim⟩

end YMFlow.M1.SU
