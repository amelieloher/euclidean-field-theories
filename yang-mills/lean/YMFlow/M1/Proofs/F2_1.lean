module

public import YMFlow.M1.Statements.Facts
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Convex.Measure
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Misc.Misc30

public section

noncomputable section

open MeasureTheory Complex

namespace YMFlow.M1.F2_1

/-! ## Completeness -/

/-! ## The Hilbert basis and the first parts of the statement -/

/-! ## Convolution -/

/-! ## The form for real `ℓ¹` fields -/

/-! ## The Laplacian -/

theorem proof : _root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
    _root_.YMFlow.Facts.LaplacianStmt := ⟨Lib.Misc.stmt, Lib.Misc.l1stmt, Lib.Misc.lapStmt⟩

end YMFlow.M1.F2_1
